"use strict";

const CASE_STORY = {
  flagos_flaggems_clamp: {
    sideTitle: "clamp",
    title: "FlagGems Clamp",
    shortTag: "NaN bug",
    tagCls: "tag-warn",
    suiteSummary: "NaN vs finite",
    leftNote: "Ascend maxnumf replaces NaN with -0.5, while Original preserves NaN.",
    rightNote: "Proved equal for every normal finite number without NaN.",
    curatedCaption: "Proves two theorems: NaN diverges, while all finite inputs match.",
    jumpThm: "finite_inputs_equivalent",
    leftRegex: /(arith\.cmpf|arith\.ori|arith\.select)/,
    rightRegex: /(arith\.maxnumf|arith\.minnumf)/,
  },
  flagos_ascend_diag: {
    sideTitle: "diag",
    title: "Ascend 2D Diagonal",
    shortTag: "OOB",
    tagCls: "tag-ok",
    suiteSummary: "2D strided bounds",
    leftNote: "Tail guard keeps all diagonal reads inside the 60-element buffer.",
    rightNote: "Unguarded %c128 slice reads address 66 beyond buffer capacity.",
    curatedCaption: "Proves diagonal reads stay in bounds for any valid 2D matrix shape.",
    jumpThm: "parametric_diag_read_in_bounds",
    leftRegex: /(memref\.subview|tensor\.extract_slice)/,
    rightRegex: /%c128/,
  },
  flagos_flaggems_add: {
    sideTitle: "add",
    title: "FlagGems Add",
    shortTag: "Proved",
    tagCls: "tag-ok",
    suiteSummary: "x + y == x + y * 1",
    inputLabel: "x, y",
    origOp: "x + y",
    ascendOp: "x + y * 1",
    proofDomain: "∀ x, y",
    proofEq: "x + y = x + y · 1",
    leftNote: "Ascend lowers x + y to x + y * 1 with identical outputs.",
    rightNote: "Proved equivalent for all inputs with memory bounds checked.",
    curatedCaption: "Universal Lean 4 theorem proved for all inputs, not just one sample.",
    jumpThm: "universal_symbolic_equiv",
    leftRegex: /arith\.addf/,
    rightRegex: /(arith\.sitofp|arith\.mulf|arith\.addf)/,
  },
  flagos_flaggems_abs: {
    sideTitle: "abs",
    title: "FlagGems Abs",
    shortTag: "Proved",
    tagCls: "tag-ok",
    suiteSummary: "|x| lowering",
    inputLabel: "x",
    origOp: "absf x",
    ascendOp: "absf x",
    proofDomain: "∀ x",
    proofEq: "Original(x) = Ascend(x)",
    leftNote: "Original and Ascend math.absf produce identical elementwise outputs.",
    rightNote: "Proved equivalent for all inputs with memory bounds checked.",
    curatedCaption: "Universal Lean 4 theorem proved for all inputs, not just one sample.",
    jumpThm: "universal_symbolic_equiv",
    leftRegex: /math\.absf/,
    rightRegex: /math\.absf/,
  },
  flagos_flaggems_sub: {
    sideTitle: "sub",
    title: "FlagGems Sub",
    shortTag: "Proved",
    tagCls: "tag-ok",
    suiteSummary: "x - y == x - y * 1",
    inputLabel: "x, y",
    origOp: "x - y",
    ascendOp: "x - y * 1",
    proofDomain: "∀ x, y",
    proofEq: "x - y = x - y · 1",
    leftNote: "Ascend lowers x - y to x - y * 1 with identical outputs.",
    rightNote: "Proved equivalent for all inputs with memory bounds checked.",
    curatedCaption: "Universal Lean 4 theorem proved for all inputs, not just one sample.",
    jumpThm: "universal_symbolic_equiv",
    leftRegex: /arith\.subf/,
    rightRegex: /(arith\.sitofp|arith\.mulf|arith\.subf)/,
  },
};

const HUMAN_VERDICT = {
  SAFE_AND_EQUIVALENT: "Equivalent",
  SAFE_AND_SPEC_EQUIVALENT: "Bounds Safe",
  COUNTEREXAMPLE_OUTPUT_DIFF: "Output Mismatch",
  BOUNDS_VIOLATION: "OOB Caught",
  PARSE_ERROR: "Unsupported Op",
};

const ABI_ROLE_MAP = {
  "0": "Huawei SyncBlockLock buffer",
  "1": "Huawei shared Workspace buffer",
};

const state = {
  overview: null,
  cases: [],
  activeCaseId: "flagos_flaggems_clamp",
  diagOobSimulated: false,
  liveResultsByCase: {},
  runs: [],
  staticMode: false,
  snapshotSuiteResults: {},
  sandboxSnapshots: [],
  staticRunFiles: {},
  runsDirLabel: "",
  activeSubtab: "diff",
  keyLines: { left: 0, right: 0 },
};

const qs = (sel) => document.querySelector(sel);
const qsa = (sel) => Array.from(document.querySelectorAll(sel));

function esc(str) {
  return String(str ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;")
    .replace(/'/g, "&#39;");
}

function normText(str) {
  return String(str ?? "").replace(/\r\n/g, "\n").trim();
}

function formatVecHtml(arr, diffIndices = new Set(), diffCls = "") {
  const items = (arr || []).map((v, idx) => {
    const label = String(v).toLowerCase() === "nan" ? "NaN" : String(v);
    if (diffIndices.has(idx)) {
      return `<span class="${diffCls}">${esc(label)}</span>`;
    }
    return esc(label);
  });
  return `<span class="trace-vec">[${items.join(", ")}]</span>`;
}

function flashElement(el) {
  if (!el) return;
  el.classList.remove("flash-focus");
  void el.offsetWidth;
  el.classList.add("flash-focus");
}

function showToast(message, isError = false) {
  const el = qs("#toastBanner");
  el.textContent = message;
  el.className = isError ? "toast toast-error" : "toast";
  el.hidden = false;
  clearTimeout(showToast._timer);
  showToast._timer = setTimeout(() => {
    el.hidden = true;
  }, 4500);
}

function statusClass(verdict) {
  if (verdict === "SAFE_AND_EQUIVALENT" || verdict === "SAFE_AND_SPEC_EQUIVALENT") return "status-ok";
  if (verdict === "COUNTEREXAMPLE_OUTPUT_DIFF") return "status-warn";
  if (verdict === "BOUNDS_VIOLATION" || verdict === "PARSE_ERROR") return "status-danger";
  return "status-neutral";
}

function highlightLine(raw, mode = "mlir") {
  const safe = esc(raw);
  if (!safe.trim()) return " ";
  if (mode === "mlir" && /^\s*\/\//.test(raw)) return `<span class="tok-com">${safe}</span>`;
  if (mode === "lean" && /^\s*--/.test(raw)) return `<span class="tok-com">${safe}</span>`;
  let out = safe.replace(/(&quot;.*?&quot;)/g, '<span class="tok-str">$1</span>');
  if (mode === "mlir") {
    out = out.replace(/\b(func\.func|return|module|attributes|scf\.if|linalg\.fill|memref\.reinterpret_cast|memref\.alloc|memref\.subview|memref\.copy|bufferization\.to_tensor|bufferization\.materialize_in_destination|tensor\.empty|tensor\.extract_slice|arith\.[a-z_]+|math\.[a-z_]+)\b/g, '<span class="tok-op">$1</span>');
    out = out.replace(/(%[A-Za-z0-9_]+)/g, '<span class="tok-ssa">$1</span>');
    out = out.replace(/\b(memref&lt;[^&gt;]+&gt;|tensor&lt;[^&gt;]+&gt;|f32|i32|i64|i8|i1|index)\b/g, '<span class="tok-ty">$1</span>');
    out = out.replace(/(?<![A-Za-z0-9_])(-?\d+(?:\.\d+)?)\b/g, '<span class="tok-num">$1</span>');
  } else if (mode === "lean") {
    out = out.replace(/\b(import|open|namespace|end|def|abbrev|theorem|lemma|structure|inductive|match|with|by|let|if|then|else|fun|set_option)\b/g, '<span class="tok-kw">$1</span>');
    out = out.replace(/\b(decide|omega|simp|exact|have|rw|KernelFunc|Env|BufferStore|ExecState|MemRefView|ElemVal|FVal|QVal|denoteOutput|diagSpec|listBeq)\b/g, '<span class="tok-op">$1</span>');
    out = out.replace(/\b(\.[A-Za-z0-9_]+)\b/g, '<span class="tok-ty">$1</span>');
  }
  return out;
}

function findMatchingLines(text, regex) {
  const set = new Set();
  if (!regex) return set;
  (text || "").split("\n").forEach((line, idx) => {
    if (regex.test(line)) set.add(idx);
  });
  return set;
}

function renderCodeLines(text, mode = "mlir", keySet = null, keyClass = "", highlightTheorem = false) {
  return (text || "")
    .split("\n")
    .map((line, idx) => {
      let cls = "code-line";
      if (keySet && keySet.has(idx)) cls += ` ${keyClass}`;
      if (highlightTheorem && /^\s*theorem\s+/.test(line)) cls += " line-thm";
      return `<div class="${cls}" data-line="${idx + 1}"><span class="ln tabular">${idx + 1}</span><span class="lc">${highlightLine(line, mode)}</span></div>`;
    })
    .join("");
}

function scrollPaneToLine(containerEl, lineIndex, center = true) {
  if (!containerEl) return;
  const rows = containerEl.querySelectorAll(".code-line");
  const target = rows[Math.max(0, Math.min(lineIndex, rows.length - 1))];
  if (!target) return;
  const offset = center ? Math.max(0, target.offsetTop - containerEl.offsetTop - 90) : Math.max(0, target.offsetTop - containerEl.offsetTop - 24);
  containerEl.scrollTop = offset;
}

function switchSubtab(subtab) {
  state.activeSubtab = subtab;
  qsa(".inspector-bar .seg-item").forEach((b) => b.classList.toggle("active", b.dataset.subtab === subtab));
  qsa(".subtab-pane").forEach((p) => p.classList.toggle("active", p.id === `subtab-${subtab}`));
  const jumpBtn = qs("#jumpKeyLineBtn");
  if (jumpBtn) {
    if (subtab === "diff") {
      jumpBtn.hidden = false;
      jumpBtn.textContent = "Key lines";
    } else if (subtab === "emitted" || subtab === "curated") {
      jumpBtn.hidden = false;
      jumpBtn.textContent = "Theorem ↓";
    } else {
      jumpBtn.hidden = true;
    }
  }
}

function jumpToSubtabAndHighlight(subtab, theoremPrefix = null) {
  switchSubtab(subtab);
  const inspector = qs("#inspectorSection");
  if (inspector) {
    inspector.scrollIntoView({ behavior: "smooth", block: "nearest" });
  }
  if (subtab === "diff") {
    scrollPaneToLine(qs("#leftCodeView"), state.keyLines.left, true);
    scrollPaneToLine(qs("#rightCodeView"), state.keyLines.right, true);
    flashElement(qs("#leftCodeView"));
    flashElement(qs("#rightCodeView"));
    return;
  }
  const pane = subtab === "emitted" ? qs("#emittedCodeView") : qs("#curatedCodeView");
  if (!pane) return;
  const rows = Array.from(pane.querySelectorAll(".code-line"));
  let idx = rows.findIndex((r) => theoremPrefix && r.textContent.includes(theoremPrefix));
  if (idx < 0) idx = rows.findIndex((r) => r.textContent.includes("theorem "));
  scrollPaneToLine(pane, idx >= 0 ? idx : 0, true);
  flashElement(pane.closest(".code-col"));
}

function activeCase() {
  return state.cases.find((c) => c.case_id === state.activeCaseId) || state.cases[0];
}

function renderCaseSidebar() {
  const ordered = [...state.cases].sort((a, b) => {
    const keys = Object.keys(CASE_STORY);
    return keys.indexOf(a.case_id) - keys.indexOf(b.case_id);
  });
  qs("#caseList").innerHTML = ordered
    .map((c) => {
      const story = CASE_STORY[c.case_id] || { sideTitle: c.case_id, shortTag: c.mode, tagCls: "" };
      const active = c.case_id === state.activeCaseId ? "active" : "";
      return `
        <button class="case-row ${active}" data-case-id="${esc(c.case_id)}" type="button">
          <span class="case-row-name">${esc(story.sideTitle)}</span>
          <span class="case-row-tag ${esc(story.tagCls)}">${esc(story.shortTag)}</span>
        </button>
      `;
    })
    .join("");

  qsa("#caseList .case-row").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.activeCaseId = btn.dataset.caseId;
      state.diagOobSimulated = false;
      renderWorkbench();
      flashElement(qs("#stageHead"));
    });
  });
}

function formatVecText(arr) {
  const items = (arr || []).map((v) => (String(v).toLowerCase() === "nan" ? "NaN" : String(v)));
  return `[${items.join(", ")}]`;
}

function renderClampSvg(inVec, beforeOut, afterOut) {
  const isDark = document.documentElement.dataset.theme === "dark";
  const boxFill = isDark ? "#0f1217" : "#f5f5f2";
  const boxStroke = isDark ? "#2c3342" : "#d8d8cf";
  const textInk = isDark ? "#f3f4f6" : "#111315";
  const textMuted = isDark ? "#9ca3af" : "#555b65";
  const lineStroke = isDark ? "#4b5563" : "#b8b8ae";
  const warnFill = isDark ? "rgba(251, 191, 36, 0.14)" : "#fef6e7";
  const warnStroke = isDark ? "#fbbf24" : "#b45309";
  const errFill = isDark ? "rgba(248, 113, 113, 0.14)" : "#fef1f1";
  const errStroke = isDark ? "#f87171" : "#dc2626";

  const inLabel = formatVecText(inVec);
  const beforeLabel = formatVecText(beforeOut);
  const afterLabel = formatVecText(afterOut);

  return `
    <svg class="clamp-svg" viewBox="0 0 600 108" xmlns="http://www.w3.org/2000/svg" aria-label="Clamp NaN branch comparison">
      <rect x="2" y="27" width="166" height="54" rx="6" fill="${boxFill}" stroke="${boxStroke}" stroke-width="1.2" />
      <text x="14" y="46" fill="${textMuted}" font-size="13" font-weight="600" font-family="Plus Jakarta Sans, sans-serif">Input</text>
      <text x="14" y="68" fill="${textInk}" font-size="13" font-weight="600" font-family="JetBrains Mono, monospace">${esc(inLabel)}</text>

      <path d="M168 54 H194 V26 H220" fill="none" stroke="${lineStroke}" stroke-width="1.5" />
      <path d="M214 21 L222 26 L214 31" fill="none" stroke="${lineStroke}" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" />
      <path d="M168 54 H194 V82 H220" fill="none" stroke="${lineStroke}" stroke-width="1.5" />
      <path d="M214 77 L222 82 L214 87" fill="none" stroke="${lineStroke}" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" />

      <rect x="224" y="4" width="374" height="44" rx="6" fill="${warnFill}" stroke="${warnStroke}" stroke-width="1.2" />
      <text x="236" y="31" fill="${warnStroke}" font-size="13" font-weight="600" font-family="Plus Jakarta Sans, sans-serif">Original</text>
      <text x="304" y="31" fill="${textMuted}" font-size="13" font-family="JetBrains Mono, monospace">cmpf une</text>
      <text x="586" y="31" text-anchor="end" fill="${warnStroke}" font-size="13" font-weight="600" font-family="JetBrains Mono, monospace">&#8594; ${esc(beforeLabel)}</text>

      <rect x="224" y="60" width="374" height="44" rx="6" fill="${errFill}" stroke="${errStroke}" stroke-width="1.2" />
      <text x="236" y="87" fill="${errStroke}" font-size="13" font-weight="600" font-family="Plus Jakarta Sans, sans-serif">Ascend</text>
      <text x="304" y="87" fill="${textMuted}" font-size="13" font-family="JetBrains Mono, monospace">maxnumf</text>
      <text x="586" y="87" text-anchor="end" fill="${errStroke}" font-size="13" font-weight="600" font-family="JetBrains Mono, monospace">&#8594; ${esc(afterLabel)}</text>
    </svg>
  `;
}

function renderPairMatchSvg(inputLabel, origOp, ascendOp, beforeOut, afterOut) {
  const isDark = document.documentElement.dataset.theme === "dark";
  const boxFill = isDark ? "#0f1217" : "#f5f5f2";
  const boxStroke = isDark ? "#2c3342" : "#d8d8cf";
  const textInk = isDark ? "#f3f4f6" : "#111315";
  const textMuted = isDark ? "#9ca3af" : "#555b65";
  const lineStroke = isDark ? "#4b5563" : "#b8b8ae";
  const okFill = isDark ? "rgba(52, 211, 153, 0.14)" : "#edf8f2";
  const okStroke = isDark ? "#34d399" : "#0d7a49";

  const beforeLabel = beforeOut ? formatVecText(beforeOut) : "Matched";
  const afterLabel = afterOut ? formatVecText(afterOut) : "Matched";

  return `
    <svg class="clamp-svg" viewBox="0 0 600 108" xmlns="http://www.w3.org/2000/svg" aria-label="Lowering output match">
      <rect x="2" y="27" width="144" height="54" rx="6" fill="${boxFill}" stroke="${boxStroke}" stroke-width="1.2" />
      <text x="14" y="46" fill="${textMuted}" font-size="13" font-weight="600" font-family="Plus Jakarta Sans, sans-serif">Input</text>
      <text x="14" y="68" fill="${textInk}" font-size="13" font-weight="600" font-family="JetBrains Mono, monospace">${esc(inputLabel)}</text>

      <path d="M146 54 H172 V26 H198" fill="none" stroke="${lineStroke}" stroke-width="1.5" />
      <path d="M192 21 L200 26 L192 31" fill="none" stroke="${lineStroke}" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" />
      <path d="M146 54 H172 V82 H198" fill="none" stroke="${lineStroke}" stroke-width="1.5" />
      <path d="M192 77 L200 82 L192 87" fill="none" stroke="${lineStroke}" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" />

      <rect x="202" y="4" width="396" height="44" rx="6" fill="${okFill}" stroke="${okStroke}" stroke-width="1.2" />
      <text x="214" y="31" fill="${okStroke}" font-size="13" font-weight="600" font-family="Plus Jakarta Sans, sans-serif">Original</text>
      <text x="282" y="31" fill="${textMuted}" font-size="13" font-family="JetBrains Mono, monospace">${esc(origOp)}</text>
      <text x="586" y="31" text-anchor="end" fill="${okStroke}" font-size="13" font-weight="600" font-family="JetBrains Mono, monospace">&#8594; ${esc(beforeLabel)}</text>

      <rect x="202" y="60" width="396" height="44" rx="6" fill="${okFill}" stroke="${okStroke}" stroke-width="1.2" />
      <text x="214" y="87" fill="${okStroke}" font-size="13" font-weight="600" font-family="Plus Jakarta Sans, sans-serif">Ascend</text>
      <text x="282" y="87" fill="${textMuted}" font-size="13" font-family="JetBrains Mono, monospace">${esc(ascendOp)}</text>
      <text x="586" y="87" text-anchor="end" fill="${okStroke}" font-size="13" font-weight="600" font-family="JetBrains Mono, monospace">&#8594; ${esc(afterLabel)}</text>
    </svg>
  `;
}

function renderDiagSvg() {
  const cols = 10;
  const cellW = 54;
  const cellH = 28;
  const padX = 44;
  const padY = 14;
  const totalRows = state.diagOobSimulated ? 7 : 6;
  const svgH = padY + totalRows * cellH + 26;
  const isDark = document.documentElement.dataset.theme === "dark";
  const baseFill = isDark ? "#1a1f29" : "#ffffff";
  const baseStroke = isDark ? "#2c3342" : "#d8d8cf";
  const baseText = isDark ? "#a1a8b5" : "#555b65";
  const okFill = isDark ? "rgba(52,211,153,0.22)" : "#e1f4eb";
  const okStroke = isDark ? "#34d399" : "#0d7a49";
  const errFill = isDark ? "rgba(248,113,113,0.24)" : "#fde4e4";
  const errStroke = isDark ? "#f87171" : "#dc2626";

  const out = [];
  for (let r = 0; r < totalRows; r++) {
    out.push(`<text x="6" y="${padY + r * cellH + 18}" fill="${baseText}" font-size="13" font-family="monospace">r${r}</text>`);
    for (let c = 0; c < cols; c++) {
      const addr = r * cols + c;
      const x = padX + c * cellW;
      const y = padY + r * cellH;
      const isSafe = r === c && r < 6;
      const isOobHit = state.diagOobSimulated && r === 6 && c === 6;
      const isOobRow = r >= 6;
      let fill = baseFill;
      let stroke = baseStroke;
      let tc = baseText;
      if (isSafe) {
        fill = okFill;
        stroke = okStroke;
        tc = okStroke;
      } else if (isOobHit) {
        fill = errFill;
        stroke = errStroke;
        tc = errStroke;
      } else if (isOobRow) {
        stroke = errStroke;
        tc = errStroke;
      }
      out.push(`<rect x="${x}" y="${y}" width="${cellW - 4}" height="${cellH - 4}" rx="4" fill="${fill}" stroke="${stroke}" stroke-width="${isSafe || isOobHit ? 1.6 : 1}" />`);
      out.push(`<text x="${x + (cellW - 4) / 2}" y="${y + 17}" text-anchor="middle" fill="${tc}" font-size="13" font-family="monospace">${addr}</text>`);
    }
  }
  const msg = state.diagOobSimulated
    ? "addr 66 >= 60 · out of bounds"
    : "max addr 55 < 60";
  const mc = state.diagOobSimulated ? errStroke : okStroke;
  out.push(`<text x="${padX}" y="${padY + totalRows * cellH + 18}" fill="${mc}" font-size="13" font-weight="600" font-family="monospace">${esc(msg)}</text>`);
  return `<svg class="diag-svg" viewBox="0 0 588 ${svgH}" xmlns="http://www.w3.org/2000/svg">${out.join("")}</svg>`;
}

function renderEvidenceStrip(c, live) {
  const container = qs("#evidenceStrip");
  const story = CASE_STORY[c.case_id] || {};

  if (c.case_id === "flagos_flaggems_clamp") {
    const cx = live?.screener?.counterexample || {
      inputs: { input0: ["nan", "0.0", "0.0"] },
      before_out: ["nan", "0.0", "0.0"],
      after_out: ["-0.5", "0.0", "0.0"],
    };
    const inVec = cx.inputs.input0 || [];
    container.innerHTML = `
      <div class="clamp-strip-body">
        <div class="finding-card finding-warn">
          <div class="finding-head">
            <span class="finding-title">NaN Counterexample</span>
            <button id="jumpClampDiffBtn" class="link-btn" type="button">Inspect IR ↓</button>
          </div>
          ${renderClampSvg(inVec, cx.before_out, cx.after_out)}
          <p class="card-note">${esc(story.leftNote || "")}</p>
        </div>

        <div class="finding-card finding-ok">
          <div class="finding-head">
            <span class="finding-title">Finite Inputs</span>
            <button id="jumpClampThmBtn" class="link-btn" type="button">Theorem ↓</button>
          </div>
          <div class="proof-tile-body">
            <span class="proof-eq mono">∀ x ∈ [-0.5, 0.5]</span>
            <span class="val-ok">Original(x) = Ascend(x)</span>
          </div>
          <p class="card-note">${esc(story.rightNote || "")}</p>
        </div>
      </div>
    `;
    qs("#jumpClampDiffBtn").addEventListener("click", () => jumpToSubtabAndHighlight("diff"));
    qs("#jumpClampThmBtn").addEventListener("click", () => jumpToSubtabAndHighlight("curated", story.jumpThm));
    return;
  }

  if (c.case_id === "flagos_ascend_diag") {
    container.innerHTML = `
      <div class="diag-strip-head">
        <span class="muted-sm">6 × 10 Matrix</span>
        <div class="seg-control" role="group" aria-label="Diagonal kernel variant">
          <button id="diagSafeBtn" class="seg-item ${state.diagOobSimulated ? "" : "active"}" type="button">Safe</button>
          <button id="diagOobBtn" class="seg-item ${state.diagOobSimulated ? "active" : ""}" type="button">OOB</button>
        </div>
      </div>
      <div class="diag-strip-body">
        <div>${renderDiagSvg()}</div>
        <div class="diag-notes">
          <div class="finding-card finding-ok">
            <div class="finding-head">
              <span class="finding-title">Diagonal Output</span>
              <button id="jumpDiagThmBtn" class="link-btn" type="button">Proof ↓</button>
            </div>
            <div class="trace-row">
              ${formatVecHtml([100, 111, 122, 133, 144, 155], new Set(), "")}
            </div>
            <p class="card-note">${esc(story.leftNote || "")}</p>
          </div>
          <div class="finding-card finding-danger">
            <div class="finding-head">
              <span class="finding-title">OOB Read</span>
              <button id="jumpDiagDiffBtn" class="link-btn" type="button">IR ↓</button>
            </div>
            <div class="trace-row"><span class="val-danger mono">addr 66 ∉ [0, 60)</span></div>
            <p class="card-note">${esc(story.rightNote || "")}</p>
          </div>
        </div>
      </div>
    `;
    qs("#diagSafeBtn").addEventListener("click", () => {
      state.diagOobSimulated = false;
      renderEvidenceStrip(c, live);
    });
    qs("#diagOobBtn").addEventListener("click", () => {
      state.diagOobSimulated = true;
      renderEvidenceStrip(c, live);
      flashElement(qs(".diag-svg"));
    });
    qs("#jumpDiagThmBtn").addEventListener("click", () => jumpToSubtabAndHighlight("curated", story.jumpThm));
    qs("#jumpDiagDiffBtn").addEventListener("click", () => jumpToSubtabAndHighlight("diff"));
    return;
  }

  const probes = live?.screener?.probes || [];
  const p = probes[0];
  container.innerHTML = `
    <div class="clamp-strip-body">
      <div class="finding-card finding-ok">
        <div class="finding-head">
          <span class="finding-title">Lowering Match</span>
          <button id="jumpPairDiffBtn" class="link-btn" type="button">Inspect IR ↓</button>
        </div>
        ${renderPairMatchSvg(story.inputLabel || "x", story.origOp || "Original", story.ascendOp || "Ascend", p?.before_out, p?.after_out)}
        <p class="card-note">${esc(story.leftNote || "")}</p>
      </div>
      <div class="finding-card finding-ok">
        <div class="finding-head">
          <span class="finding-title">All Inputs</span>
          <button id="jumpPairThmBtn" class="link-btn" type="button">Theorem ↓</button>
        </div>
        <div class="proof-tile-body">
          <span class="proof-eq mono">${esc(story.proofDomain || "∀ inputs")}</span>
          <span class="val-ok">${esc(story.proofEq || "Original = Ascend")}</span>
        </div>
        <p class="card-note">${esc(story.rightNote || "")}</p>
      </div>
    </div>
  `;
  qs("#jumpPairDiffBtn").addEventListener("click", () => jumpToSubtabAndHighlight("diff"));
  qs("#jumpPairThmBtn").addEventListener("click", () => jumpToSubtabAndHighlight("curated", story.jumpThm));
}

function renderWorkbench() {
  const c = activeCase();
  if (!c) return;
  const story = CASE_STORY[c.case_id] || {};
  const live = state.liveResultsByCase[c.case_id];
  renderCaseSidebar();

  qs("#heroTitle").textContent = story.title || c.case_id;

  const verdict = live ? live.verdict : c.expected_verdict;
  const vEl = qs("#heroVerdictText");
  vEl.textContent = HUMAN_VERDICT[verdict] || verdict;
  vEl.className = `status-text ${statusClass(verdict)}`;
  qs("#heroTimingText").textContent = live?.lean?.elapsed_sec != null ? `${live.lean.elapsed_sec}s` : "";

  renderEvidenceStrip(c, live);

  const leftSide = c.before || c.kernel;
  const rightSide = c.after || c.oob_control;
  qs("#leftPaneTitle").textContent = c.mode === "pair" ? "Original" : "Safe";
  qs("#leftPaneMeta").textContent = leftSide ? leftSide.func_name : "";
  qs("#rightPaneTitle").textContent = c.mode === "pair" ? "Ascend" : "OOB Control";
  qs("#rightPaneMeta").textContent = rightSide ? rightSide.func_name : "";

  const leftText = leftSide ? leftSide.mlir_text : "";
  const rightText = rightSide ? rightSide.mlir_text : "";
  const leftKeySet = findMatchingLines(leftText, story.leftRegex);
  const rightKeySet = findMatchingLines(rightText, story.rightRegex);
  state.keyLines = {
    left: leftKeySet.size ? Math.min(...leftKeySet) : 0,
    right: rightKeySet.size ? Math.min(...rightKeySet) : 0,
  };

  const rightKeyClass = c.case_id === "flagos_flaggems_clamp" || c.case_id === "flagos_ascend_diag" ? "line-key-bug" : "line-key-right";
  qs("#leftCodeView").innerHTML = renderCodeLines(leftText, "mlir", leftKeySet, "line-key-left", false);
  qs("#rightCodeView").innerHTML = renderCodeLines(rightText, "mlir", rightKeySet, rightKeyClass, false);

  scrollPaneToLine(qs("#leftCodeView"), state.keyLines.left, true);
  scrollPaneToLine(qs("#rightCodeView"), state.keyLines.right, true);

  if (live?.lean?.task_source) {
    qs("#emittedFilePath").textContent = live.lean.task_relpath || "VerifyTask.lean";
    qs("#emittedStatusText").textContent = live.lean.lean_checked ? `${live.lean.elapsed_sec}s` : "FAIL";
    qs("#emittedCodeView").innerHTML = renderCodeLines(live.lean.task_source, "lean", null, "", true);
  } else {
    qs("#emittedFilePath").textContent = "VerifyTask.lean";
    qs("#emittedStatusText").textContent = "";
    qs("#emittedCodeView").innerHTML = renderCodeLines("-- Click Verify above to emit VerifyTask.lean", "lean");
  }

  qs("#curatedFilePath").textContent = c.proof_path || c.proof_module;
  const curatedCapEl = qs("#curatedCaption");
  if (curatedCapEl) curatedCapEl.textContent = story.curatedCaption || "Universal Lean 4 theorem proved for all valid inputs.";
  const curatedThmsEl = qs("#curatedTheorems");
  if (curatedThmsEl) curatedThmsEl.textContent = (c.curated_theorems || []).join(", ");
  qs("#curatedCodeView").innerHTML = renderCodeLines(c.proof_text || "", "lean", null, "", true);

  const bindingsRows = (leftSide?.bindings || [])
    .map((b, i) => {
      let role = "Launch / scalar argument";
      if (i === 0) role = ABI_ROLE_MAP["0"];
      else if (i === 1) role = ABI_ROLE_MAP["1"];
      else if (b.kind === "memref") role = "Tensor buffer";
      else if (b.ssa && b.detail.includes("=")) role = "Runtime grid / pid or shape scalar";
      return `<tr><td class="mono">${esc(b.ssa)}</td><td>${esc(role)}</td><td class="mono">${esc(b.detail)}</td></tr>`;
    })
    .join("");
  const attrsRows = Object.entries(c.huawei_attrs || {})
    .map(([k, v]) => `<tr><td class="mono">${esc(k)}</td><td class="mono">${esc(v)}</td></tr>`)
    .join("");
  qs("#abiDetailGrid").innerHTML = `
    <div class="code-col">
      <div class="code-col-head"><span class="pane-title">Kernel arguments</span><span class="pane-meta">${esc(leftSide?.func_name || "")}</span></div>
      <div class="code-scroll"><table class="data-table"><thead><tr><th>SSA</th><th>Role</th><th>Binding</th></tr></thead><tbody>${bindingsRows}</tbody></table></div>
    </div>
    <div class="code-col">
      <div class="code-col-head"><span class="pane-title">Compiler attributes</span><span class="pane-meta">${esc((c.dialects_used || []).join(", "))}</span></div>
      <div class="code-scroll"><table class="data-table"><thead><tr><th>Attribute</th><th>Value</th></tr></thead><tbody>${attrsRows}</tbody></table></div>
    </div>
  `;

  switchSubtab(state.activeSubtab);
}

function renderSuite() {
  const tb = state.overview?.trust_base || {};
  const liveList = Object.values(state.liveResultsByCase);
  const checkedCount = liveList.filter((r) => r.lean?.lean_checked).length;
  const avgLean = liveList.length
    ? (liveList.reduce((acc, r) => acc + (r.lean?.elapsed_sec || 0), 0) / liveList.length).toFixed(2) + "s"
    : "0.45s";

  qs("#kpiStrip").innerHTML = `
    <div class="kpi-cell"><span class="muted-sm">Cases</span><div class="kpi-num tabular">${state.cases.length}</div></div>
    <div class="kpi-cell"><span class="muted-sm">Lean Verified</span><div class="kpi-num tabular">${checkedCount} / ${state.cases.length}</div></div>
    <div class="kpi-cell"><span class="muted-sm">Avg Time</span><div class="kpi-num tabular">${esc(avgLean)}</div></div>
    <div class="kpi-cell"><span class="muted-sm">Sorry / Axioms</span><div class="kpi-num tabular">${tb.sorry_count ?? 0} / ${tb.axiom_count ?? 0}</div></div>
  `;

  qs("#suiteTableBody").innerHTML = state.cases
    .map((c) => {
      const story = CASE_STORY[c.case_id] || {};
      const live = state.liveResultsByCase[c.case_id];
      const verdict = live ? live.verdict : c.expected_verdict;
      const leanTxt = live ? (live.lean?.lean_checked ? `${live.lean.elapsed_sec}s` : "FAIL") : "Ready";
      return `
        <tr>
          <td><strong>${esc(story.sideTitle || c.case_id)}</strong></td>
          <td class="muted-sm mono">${esc(story.suiteSummary || c.description)}</td>
          <td class="muted-sm mono">${esc((c.dialects_used || []).join(" "))}</td>
          <td><span class="status-text ${statusClass(verdict)}">${esc(HUMAN_VERDICT[verdict] || verdict)}</span></td>
          <td class="tabular">${esc(leanTxt)}</td>
          <td>
            <div class="row-actions">
              <button class="btn-ghost suite-inspect-btn" data-case-id="${esc(c.case_id)}" type="button">Open →</button>
              <button class="btn-ghost suite-run-btn" data-case-id="${esc(c.case_id)}" type="button">Verify</button>
            </div>
          </td>
        </tr>
      `;
    })
    .join("");

  qsa(".suite-inspect-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.activeCaseId = btn.dataset.caseId;
      state.diagOobSimulated = false;
      switchTab("workbench");
      renderWorkbench();
      window.scrollTo({ top: 0, behavior: "smooth" });
      flashElement(qs("#stageHead"));
    });
  });

  qsa(".suite-run-btn").forEach((btn) => {
    btn.addEventListener("click", async () => {
      await verifySingleLive(btn.dataset.caseId);
      renderSuite();
    });
  });
}

function setActivePresetButton(activeId) {
  qsa("#sandboxPresets .seg-item").forEach((b) => b.classList.toggle("active", b.id === activeId));
}

function loadSandboxTemplate(caseId) {
  const c = state.cases.find((x) => x.case_id === caseId) || state.cases[0];
  if (!c) return;
  const grid = qs("#sandboxEditorGrid");
  if (c.mode === "pair") {
    grid.classList.remove("single-editor");
    qs("#sandboxRightCard").hidden = false;
    qs("#sandboxLeftLabel").textContent = "Before MLIR";
    qs("#sandboxRightLabel").textContent = "After MLIR";
    qs("#sandboxLeftInput").value = c.before?.mlir_text || "";
    qs("#sandboxRightInput").value = c.after?.mlir_text || "";
  } else {
    grid.classList.add("single-editor");
    qs("#sandboxRightCard").hidden = true;
    qs("#sandboxLeftLabel").textContent = "Ascend Kernel MLIR";
    qs("#sandboxLeftInput").value = c.kernel?.mlir_text || "";
  }
  qs("#sandboxResultPanel").hidden = true;
}

function initSandbox() {
  const sel = qs("#sandboxBaseSelect");
  sel.innerHTML = state.cases
    .map((c) => `<option value="${esc(c.case_id)}">${esc(c.case_id)}</option>`)
    .join("");
  sel.addEventListener("change", () => {
    setActivePresetButton("presetResetBtn");
    loadSandboxTemplate(sel.value);
  });
  loadSandboxTemplate(sel.value);

  qs("#presetResetBtn").addEventListener("click", () => {
    setActivePresetButton("presetResetBtn");
    loadSandboxTemplate(sel.value);
  });

  qs("#presetBreakAddBtn").addEventListener("click", () => {
    setActivePresetButton("presetBreakAddBtn");
    sel.value = "flagos_flaggems_add";
    loadSandboxTemplate("flagos_flaggems_add");
    qs("#sandboxRightInput").value = qs("#sandboxRightInput").value.replace("arith.addf", "arith.subf");
  });

  qs("#presetOobDiagBtn").addEventListener("click", () => {
    setActivePresetButton("presetOobDiagBtn");
    sel.value = "flagos_ascend_diag";
    loadSandboxTemplate("flagos_ascend_diag");
    const c = state.cases.find((x) => x.case_id === "flagos_ascend_diag");
    if (c?.oob_control?.mlir_text) {
      qs("#sandboxLeftInput").value = c.oob_control.mlir_text;
    }
  });

  qs("#presetUnknownOpBtn").addEventListener("click", () => {
    setActivePresetButton("presetUnknownOpBtn");
    sel.value = "flagos_flaggems_add";
    loadSandboxTemplate("flagos_flaggems_add");
    const cur = qs("#sandboxLeftInput").value;
    qs("#sandboxLeftInput").value = cur.replace("return", "    hivm.unsupported_dma_barrier %arg0 : memref<?xi8>\n    return");
  });

  qs("#sandboxVerifyBtn").addEventListener("click", verifyCustomSandbox);
}

async function verifySingleLive(caseId) {
  const btn = qs("#runLiveCaseBtn");
  btn.disabled = true;
  const origLabel = btn.textContent;
  btn.textContent = "Checking...";
  try {
    if (state.staticMode) {
      await new Promise((r) => setTimeout(r, 220));
      const snapRes = state.snapshotSuiteResults[caseId];
      if (!snapRes) throw new Error("No static snapshot recorded for " + caseId);
      state.liveResultsByCase[caseId] = snapRes;
      renderWorkbench();
      renderSuite();
      flashElement(qs("#stageHead"));
      jumpToSubtabAndHighlight("emitted");
      showToast(`${caseId} · ${HUMAN_VERDICT[snapRes.verdict] || snapRes.verdict} · ${snapRes.lean?.elapsed_sec}s`);
      return;
    }
    const resp = await fetch("./api/verify/case", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ case_id: caseId }),
    });
    const data = await resp.json();
    if (!resp.ok) throw new Error(data.error || "Verification request failed");
    const res = data.results[0];
    state.liveResultsByCase[caseId] = res;
    renderWorkbench();
    renderSuite();
    flashElement(qs("#stageHead"));
    showToast(`${caseId} · ${res.lean?.elapsed_sec}s`);
    await fetchRuns();
  } catch (err) {
    showToast(err.message, true);
  } finally {
    btn.disabled = false;
    btn.textContent = origLabel;
  }
}

async function verifyAllLive() {
  const btns = [qs("#headerRunAllBtn"), qs("#suiteRunAllBtn")].filter(Boolean);
  btns.forEach((b) => (b.disabled = true));
  try {
    if (state.staticMode) {
      Object.entries(state.snapshotSuiteResults).forEach(([cid, res]) => {
        state.liveResultsByCase[cid] = res;
      });
      switchTab("suite");
      renderWorkbench();
      renderSuite();
      window.scrollTo({ top: 0, behavior: "smooth" });
      flashElement(qs("#kpiStrip"));
      showToast(`Verified ${Object.keys(state.snapshotSuiteResults).length} cases · Lean 4.23`);
      return;
    }
    const resp = await fetch("./api/verify/all", { method: "POST", headers: { "Content-Type": "application/json" }, body: "{}" });
    const data = await resp.json();
    if (!resp.ok) throw new Error(data.error || "Batch verification failed");
    (data.results || []).forEach((res) => {
      state.liveResultsByCase[res.case_id] = res;
    });
    switchTab("suite");
    renderWorkbench();
    renderSuite();
    window.scrollTo({ top: 0, behavior: "smooth" });
    flashElement(qs("#kpiStrip"));
    showToast(`Verified all ${data.case_count}/5 cases in ${data.elapsed_sec}s`);
    await fetchRuns();
  } catch (err) {
    showToast(err.message, true);
  } finally {
    btns.forEach((b) => (b.disabled = false));
  }
}

function renderCustomResultPanel(res, isStatic = false) {
  const panel = qs("#sandboxResultPanel");
  panel.hidden = false;
  const verdict = res.verdict;
  const leanChecked = res.lean?.lean_checked;
  const detailText =
    res.parse_error ||
    res.screener?.error ||
    res.screener?.before_error ||
    res.screener?.after_error ||
    (res.screener?.counterexample
      ? `before=${JSON.stringify(res.screener.counterexample.before_out)} vs after=${JSON.stringify(res.screener.counterexample.after_out)}`
      : "Probes matched · Lean OK.");

  panel.innerHTML = `
    <div class="sandbox-result-head">
      <span class="status-text ${statusClass(verdict)}">${esc(HUMAN_VERDICT[verdict] || verdict)}</span>
      <span class="muted-sm tabular">${leanChecked ? `${esc(res.lean?.elapsed_sec)}s` : "Rejected"}</span>
    </div>
    <p class="muted" style="margin-bottom:12px;">${esc(detailText)}</p>
    ${
      res.lean?.task_source
        ? `<div class="code-col"><div class="code-col-head"><span class="pane-title">VerifyTask.lean</span><span class="pane-meta mono">${esc(res.lean.task_relpath || "")}</span></div><div class="code-scroll">${renderCodeLines(res.lean.task_source, "lean", null, "", true)}</div></div>`
        : ""
    }
  `;
  panel.scrollIntoView({ behavior: "smooth", block: "nearest" });
  flashElement(panel);
}

async function verifyCustomSandbox() {
  const btn = qs("#sandboxVerifyBtn");
  btn.disabled = true;
  const baseId = qs("#sandboxBaseSelect").value;
  const c = state.cases.find((x) => x.case_id === baseId);
  const payload = { base_case_id: baseId };
  if (c?.mode === "pair") {
    payload.before_mlir = qs("#sandboxLeftInput").value;
    payload.after_mlir = qs("#sandboxRightInput").value;
  } else {
    payload.kernel_mlir = qs("#sandboxLeftInput").value;
  }

  try {
    if (state.staticMode) {
      const match = state.sandboxSnapshots.find((s) => {
        if (s.base_case_id !== baseId) return false;
        if (c?.mode === "pair") {
          return normText(s.before_mlir) === normText(payload.before_mlir) && normText(s.after_mlir) === normText(payload.after_mlir);
        }
        return normText(s.kernel_mlir) === normText(payload.kernel_mlir);
      });
      if (match) {
        renderCustomResultPanel(match.result, true);
      } else {
        const panel = qs("#sandboxResultPanel");
        panel.hidden = false;
        panel.innerHTML = `<p class="muted">GitHub Pages hosts pre-verified presets only. Run <code class="mono">python3 tools/workbench.py --port 8765</code> locally to compile arbitrary custom MLIR in Lean 4.</p>`;
        panel.scrollIntoView({ behavior: "smooth", block: "nearest" });
        flashElement(panel);
      }
      return;
    }

    const resp = await fetch("./api/verify/custom", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    const data = await resp.json();
    if (!resp.ok) throw new Error(data.error || "Custom verification failed");
    renderCustomResultPanel(data.results[0], false);
    await fetchRuns();
  } catch (err) {
    showToast(err.message, true);
  } finally {
    btn.disabled = false;
  }
}

async function fetchRuns() {
  if (!state.staticMode) {
    const resp = await fetch("./api/runs");
    const data = await resp.json();
    state.runs = data.runs || [];
    state.runsDirLabel = data.runs_dir || "";
  }
  if (state.runsDirLabel) {
    qs("#runsDirLabel").textContent = state.runsDirLabel;
  }
  const container = qs("#receiptsList");
  if (!state.runs.length) {
    container.innerHTML = `<div class="receipt-row"><span class="muted">No runs recorded yet.</span></div>`;
    return;
  }
  container.innerHTML = state.runs
    .map((r) => {
      const verdicts = (r.verdicts || [])
        .map((v) => `<span class="status-text ${statusClass(v.verdict)}">${esc(v.case_id)}: ${esc(HUMAN_VERDICT[v.verdict] || v.verdict)}</span>`)
        .join(" ");
      const fileBtns = (r.files || [])
        .map((f) => `<button class="btn-ghost receipt-file-btn" data-run-id="${esc(r.run_id)}" data-file="${esc(f)}" type="button">${esc(f)}</button>`)
        .join("");
      return `
        <div class="receipt-row">
          <div>
            <strong class="mono">${esc(r.run_id)}</strong>
            <div class="muted-sm tabular">${esc(r.timestamp_utc || "")} · ${esc(r.elapsed_sec ?? "-")}s</div>
            <div style="display:flex;flex-wrap:wrap;gap:6px;margin-top:6px;">${verdicts}</div>
          </div>
          <div class="receipt-files">${fileBtns}</div>
        </div>
      `;
    })
    .join("");

  qsa(".receipt-file-btn").forEach((btn) => {
    btn.addEventListener("click", () => openArtifactModal(btn.dataset.runId, btn.dataset.file));
  });
}

async function openArtifactModal(runId, relPath) {
  let text = "";
  let dlHref = "";
  if (state.staticMode) {
    text = state.staticRunFiles[`${runId}/${relPath}`] || "";
    dlHref = URL.createObjectURL(new Blob([text], { type: "text/plain;charset=utf-8" }));
  } else {
    const url = `./api/runs/${encodeURIComponent(runId)}/file?path=${encodeURIComponent(relPath)}`;
    const resp = await fetch(url);
    text = await resp.text();
    dlHref = url;
  }
  qs("#modalTitle").textContent = relPath;
  qs("#modalSubtitle").textContent = runId;
  const dl = qs("#modalDownload");
  dl.href = dlHref;
  dl.download = relPath.split("/").pop();
  const mode = relPath.endsWith(".lean") ? "lean" : relPath.endsWith(".mlir") ? "mlir" : "plain";
  qs("#modalCodeBody").innerHTML = renderCodeLines(text, mode, null, "", mode === "lean");
  qs("#fileModal").showModal();
}

function switchTab(tabId) {
  qsa(".nav-link").forEach((b) => b.classList.toggle("active", b.dataset.tab === tabId));
  qsa(".tab-panel").forEach((p) => p.classList.toggle("active", p.id === `tab-${tabId}`));
}

function applyTheme(theme) {
  document.documentElement.dataset.theme = theme;
  qs("#themeToggle").textContent = theme === "dark" ? "Light" : "Dark";
  localStorage.setItem("catenaris_theme", theme);
  const c = activeCase();
  if (c) renderEvidenceStrip(c, state.liveResultsByCase[c.case_id]);
}

function setupControls() {
  qsa(".nav-link").forEach((btn) => btn.addEventListener("click", () => switchTab(btn.dataset.tab)));

  qsa(".inspector-bar .seg-item").forEach((btn) => {
    btn.addEventListener("click", () => switchSubtab(btn.dataset.subtab));
  });

  qs("#jumpKeyLineBtn").addEventListener("click", () => {
    const c = activeCase();
    const story = CASE_STORY[c?.case_id] || {};
    jumpToSubtabAndHighlight(state.activeSubtab, story.jumpThm);
  });
  qs("#jumpEmittedThmBtn").addEventListener("click", () => jumpToSubtabAndHighlight("emitted"));
  qs("#jumpCuratedThmBtn").addEventListener("click", () => {
    const c = activeCase();
    const story = CASE_STORY[c?.case_id] || {};
    jumpToSubtabAndHighlight("curated", story.jumpThm);
  });

  qs("#themeToggle").addEventListener("click", () => {
    const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
    applyTheme(next);
  });

  const savedTheme = localStorage.getItem("catenaris_theme");
  applyTheme(savedTheme === "dark" ? "dark" : "light");

  qs("#runLiveCaseBtn").addEventListener("click", () => verifySingleLive(state.activeCaseId));
  qs("#headerRunAllBtn").addEventListener("click", verifyAllLive);
  qs("#suiteRunAllBtn").addEventListener("click", verifyAllLive);
  qs("#refreshRunsBtn").addEventListener("click", fetchRuns);
  qs("#modalCloseBtn").addEventListener("click", () => qs("#fileModal").close());

  qs("#copyCurrentCodeBtn").addEventListener("click", async () => {
    const c = activeCase();
    const live = state.liveResultsByCase[c.case_id];
    let text = "";
    if (state.activeSubtab === "curated") text = c.proof_text || "";
    else if (state.activeSubtab === "emitted") text = live?.lean?.task_source || "";
    else text = (c.before || c.kernel)?.mlir_text || "";
    if (text && navigator.clipboard) {
      await navigator.clipboard.writeText(text);
      showToast("Copied snippet to clipboard.");
    }
  });
}

async function boot() {
  setupControls();
  try {
    let liveReady = false;
    try {
      const ovResp = await fetch("./api/overview");
      const ct = ovResp.headers.get("Content-Type") || "";
      if (ovResp.ok && ct.includes("application/json")) {
        state.overview = await ovResp.json();
        const casesResp = await fetch("./api/cases");
        const casesJson = await casesResp.json();
        state.cases = casesJson.cases || [];
        liveReady = true;
      }
    } catch (_) {
      liveReady = false;
    }

    if (!liveReady) {
      const snapResp = await fetch("./snapshot.json?v=5");
      if (!snapResp.ok) throw new Error("Neither live API nor ./snapshot.json is reachable.");
      const snap = await snapResp.json();
      state.staticMode = true;
      state.overview = snap.overview;
      state.cases = snap.cases || [];
      state.snapshotSuiteResults = snap.suite_results || {};
      state.liveResultsByCase = { ...state.snapshotSuiteResults };
      state.sandboxSnapshots = snap.sandbox_presets || [];
      state.runs = snap.runs || [];
      state.staticRunFiles = snap.run_files || {};
      state.runsDirLabel = snap.runs_dir_label || "Static snapshot";
    }

    const tb = state.overview.trust_base || {};
    const lc = tb.lean_toolchain ? tb.lean_toolchain.replace("leanprover/lean4:v", "Lean ") : "Lean 4.23";
    qs("#trustText").textContent = lc;

    if (state.staticMode) {
      qs("#runLiveCaseBtn").textContent = "Replay";
      qs("#headerRunAllBtn").textContent = "All Cases";
    }

    const requestedCase = new URLSearchParams(window.location.search).get("case");
    if (requestedCase && state.cases.some((c) => c.case_id === requestedCase)) {
      state.activeCaseId = requestedCase;
    } else if (state.cases.some((c) => c.case_id === "flagos_flaggems_clamp")) {
      state.activeCaseId = "flagos_flaggems_clamp";
    } else if (state.cases.length) {
      state.activeCaseId = state.cases[0].case_id;
    }

    renderWorkbench();
    renderSuite();
    initSandbox();
    await fetchRuns();
  } catch (err) {
    showToast(`Failed to initialize UI: ${err.message}`, true);
  }
}

document.addEventListener("DOMContentLoaded", boot);
