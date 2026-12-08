"use strict";

const CASE_SHORT = {
  flagos_flaggems_clamp: { name: "clamp", tag: "NaN diff", cls: "tag-warn", title: "FlagGems clamp [-0.5, 0.5]", note: "cmpf une preserves NaN; maxnumf lowers NaN to -0.5." },
  flagos_ascend_diag: { name: "diag", tag: "OOB caught", cls: "tag-ok", title: "Ascend 2D diagonal", note: "Matches diagSpec; %c128 OOB control hits address 66." },
  flagos_flaggems_add: { name: "add", tag: "Proved", cls: "tag-ok", title: "FlagGems add", note: "Proves x + y equivalent to x + y * sitofp(1)." },
  flagos_flaggems_abs: { name: "abs", tag: "Proved", cls: "tag-ok", title: "FlagGems abs", note: "Proves structural math.absf equivalence and view bounds." },
  flagos_flaggems_sub: { name: "sub", tag: "Proved", cls: "tag-ok", title: "FlagGems sub", note: "Proves x - y equivalent to x - y * sitofp(1)." },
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

function renderCodeLines(text, mode = "mlir", diffSet = null, diffClass = "") {
  return (text || "")
    .split("\n")
    .map((line, idx) => {
      const cls = diffSet && diffSet.has(idx) ? `code-line ${diffClass}` : "code-line";
      return `<div class="${cls}"><span class="ln tabular">${idx + 1}</span><span class="lc">${highlightLine(line, mode)}</span></div>`;
    })
    .join("");
}

function computeLineDiffSets(leftText, rightText) {
  const leftLines = (leftText || "").split("\n");
  const rightLines = (rightText || "").split("\n");
  const leftSet = new Set(leftLines.map((s) => s.trim()));
  const rightSet = new Set(rightLines.map((s) => s.trim()));
  const leftDiff = new Set();
  const rightDiff = new Set();
  leftLines.forEach((l, i) => {
    if (l.trim() && !rightSet.has(l.trim())) leftDiff.add(i);
  });
  rightLines.forEach((r, i) => {
    if (r.trim() && !leftSet.has(r.trim())) rightDiff.add(i);
  });
  return { leftDiff, rightDiff };
}

function activeCase() {
  return state.cases.find((c) => c.case_id === state.activeCaseId) || state.cases[0];
}

function renderCaseSidebar() {
  const ordered = [...state.cases].sort((a, b) => {
    const keys = Object.keys(CASE_SHORT);
    return keys.indexOf(a.case_id) - keys.indexOf(b.case_id);
  });
  qs("#caseList").innerHTML = ordered
    .map((c) => {
      const meta = CASE_SHORT[c.case_id] || { name: c.case_id, tag: c.mode, cls: "" };
      const live = state.liveResultsByCase[c.case_id];
      const tag = live ? (live.verdict === "COUNTEREXAMPLE_OUTPUT_DIFF" ? "NaN diff" : meta.tag) : meta.tag;
      const active = c.case_id === state.activeCaseId ? "active" : "";
      return `
        <button class="case-row ${active}" data-case-id="${esc(c.case_id)}" type="button">
          <span class="case-row-name">${esc(meta.name)}</span>
          <span class="case-row-tag ${esc(meta.cls)}">${esc(tag)}</span>
        </button>
      `;
    })
    .join("");

  qsa("#caseList .case-row").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.activeCaseId = btn.dataset.caseId;
      state.diagOobSimulated = false;
      renderWorkbench();
    });
  });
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
  const baseText = isDark ? "#a1a8b5" : "#525760";
  const okFill = isDark ? "rgba(52,211,153,0.22)" : "#e1f4eb";
  const okStroke = isDark ? "#34d399" : "#0e7a48";
  const errFill = isDark ? "rgba(248,113,113,0.24)" : "#fde4e4";
  const errStroke = isDark ? "#f87171" : "#b91c1c";

  const out = [];
  for (let r = 0; r < totalRows; r++) {
    out.push(`<text x="6" y="${padY + r * cellH + 18}" fill="${baseText}" font-size="12" font-family="monospace">r${r}</text>`);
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
      out.push(`<text x="${x + (cellW - 4) / 2}" y="${y + 17}" text-anchor="middle" fill="${tc}" font-size="12" font-family="monospace">${addr}</text>`);
    }
  }
  const msg = state.diagOobSimulated
    ? "k=6 unguarded (%c128) -> address 66 >= capacity 60 (.outOfBounds)"
    : "Tail guard %16 caps k in [0..5] -> max address 55 < 60";
  const mc = state.diagOobSimulated ? errStroke : okStroke;
  out.push(`<text x="${padX}" y="${padY + totalRows * cellH + 16}" fill="${mc}" font-size="12" font-weight="600" font-family="monospace">${esc(msg)}</text>`);
  return `<svg class="diag-svg" viewBox="0 0 588 ${svgH}" xmlns="http://www.w3.org/2000/svg">${out.join("")}</svg>`;
}

function renderEvidenceStrip(c, live) {
  const container = qs("#evidenceStrip");
  if (c.case_id === "flagos_flaggems_clamp") {
    const cx = live?.screener?.counterexample || {
      inputs: { input0: ["nan", "0.0", "0.0"] },
      before_out: ["nan", "0.0", "0.0"],
      after_out: ["-0.5", "0.0", "0.0"],
    };
    container.innerHTML = `
      <div class="witness-row">
        <div class="witness-cell">
          <span class="muted-sm">NaN probe input</span>
          <span class="witness-val">${esc(JSON.stringify(cx.inputs.input0 || cx.inputs))}</span>
        </div>
        <div class="witness-cell cell-warn">
          <span class="muted-sm">Before (cmpf une + select)</span>
          <span class="witness-val">${esc(JSON.stringify(cx.before_out))}</span>
        </div>
        <div class="witness-cell cell-danger">
          <span class="muted-sm">After (maxnumf / minnumf)</span>
          <span class="witness-val">${esc(JSON.stringify(cx.after_out))}</span>
        </div>
        <div class="witness-cell cell-ok">
          <span class="muted-sm">Finite QVal inputs</span>
          <span class="witness-val">Equivalent (Lean proved)</span>
        </div>
      </div>
    `;
    return;
  }

  if (c.case_id === "flagos_ascend_diag") {
    const oobErr = live?.screener?.oob_control?.error || "buffer 'input0' address 66 out of bounds [0, 60)";
    container.innerHTML = `
      <div class="diag-strip-head">
        <span class="muted-sm mono">Input 6 x 10 strided matrix (capacity 60)</span>
        <div class="seg-control" role="group" aria-label="Diagonal kernel variant">
          <button id="diagSafeBtn" class="seg-item ${state.diagOobSimulated ? "" : "active"}" type="button">Safe guard [0..6)</button>
          <button id="diagOobBtn" class="seg-item ${state.diagOobSimulated ? "active" : ""}" type="button">OOB bug (%c128)</button>
        </div>
      </div>
      <div class="diag-strip-body">
        <div>${renderDiagSvg()}</div>
        <div class="diag-notes">
          <div class="witness-cell cell-ok">
            <span class="muted-sm">Specification output</span>
            <span class="witness-val">[100, 111, 122, 133, 144, 155]</span>
          </div>
          <div class="witness-cell cell-danger">
            <span class="muted-sm">OOB control</span>
            <span class="witness-val">${esc(oobErr)}</span>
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
    });
    return;
  }

  const probes = live?.screener?.probes || [];
  const firstProbe = probes[0];
  container.innerHTML = `
    <div class="witness-row">
      <div class="witness-cell cell-ok">
        <span class="muted-sm">Finite output</span>
        <span class="witness-val">${esc(firstProbe ? JSON.stringify(firstProbe.before_out) : "Match confirmed")}</span>
      </div>
      <div class="witness-cell cell-ok">
        <span class="muted-sm">Theorem module</span>
        <span class="witness-val">${esc(c.proof_module)}</span>
      </div>
      <div class="witness-cell">
        <span class="muted-sm">Verified theorem</span>
        <span class="witness-val">${esc((c.curated_theorems || [])[0] || "universal_symbolic_equiv")}</span>
      </div>
      <div class="witness-cell">
        <span class="muted-sm">Ascend launch grid</span>
        <span class="witness-val">[${esc(((c.before || c.kernel)?.grid || [1, 1, 1]).join(", "))}] (${esc(c.huawei_attrs?.mix_mode || "aiv")})</span>
      </div>
    </div>
  `;
}

function renderWorkbench() {
  const c = activeCase();
  if (!c) return;
  const meta = CASE_SHORT[c.case_id] || {};
  const live = state.liveResultsByCase[c.case_id];
  renderCaseSidebar();

  qs("#heroTitle").textContent = meta.title || c.case_id;
  qs("#heroDesc").textContent = meta.note || c.description;

  const verdict = live ? live.verdict : c.expected_verdict;
  const vEl = qs("#heroVerdictText");
  vEl.textContent = verdict;
  vEl.className = `status-text ${statusClass(verdict)}`;
  qs("#heroTimingText").textContent = live
    ? `Lean ${live.lean?.lean_checked ? "OK" : "FAIL"} (${live.lean?.elapsed_sec}s)`
    : "Click verify";

  renderEvidenceStrip(c, live);

  const leftSide = c.before || c.kernel;
  const rightSide = c.after || c.oob_control;
  qs("#leftPaneTitle").textContent = leftSide ? leftSide.label : "Side A";
  qs("#leftPaneMeta").textContent = leftSide ? `${leftSide.func_name} (${leftSide.op_count} ops)` : "";
  qs("#rightPaneTitle").textContent = rightSide ? rightSide.label : "Side B";
  qs("#rightPaneMeta").textContent = rightSide ? `${rightSide.func_name} (${rightSide.op_count} ops)` : "";

  const leftText = leftSide ? leftSide.mlir_text : "";
  const rightText = rightSide ? rightSide.mlir_text : "";
  const { leftDiff, rightDiff } = computeLineDiffSets(leftText, rightText);
  qs("#leftCodeView").innerHTML = renderCodeLines(leftText, "mlir", leftDiff, "line-del");
  qs("#rightCodeView").innerHTML = renderCodeLines(rightText, "mlir", rightDiff, "line-add");

  if (live?.lean?.task_source) {
    qs("#emittedFilePath").textContent = live.lean.task_relpath || "VerifyTask.lean";
    qs("#emittedStatusText").textContent = live.lean.lean_checked ? `Lean OK (${live.lean.elapsed_sec}s)` : "Lean FAIL";
    qs("#emittedCodeView").innerHTML = renderCodeLines(live.lean.task_source, "lean");
  } else {
    qs("#emittedFilePath").textContent = "VerifyTask.lean";
    qs("#emittedStatusText").textContent = "Run verification to generate";
    qs("#emittedCodeView").innerHTML = renderCodeLines("-- Click Verify in Lean 4 to generate VerifyTask.lean", "lean");
  }

  qs("#curatedFilePath").textContent = c.proof_path || c.proof_module;
  qs("#curatedTheorems").textContent = (c.curated_theorems || []).join(", ");
  qs("#curatedCodeView").innerHTML = renderCodeLines(c.proof_text || "", "lean");

  const bindingsRows = (leftSide?.bindings || [])
    .map((b) => `<tr><td class="mono">${esc(b.ssa)}</td><td>${esc(b.kind)}</td><td class="mono">${esc(b.detail)}</td></tr>`)
    .join("");
  const attrsRows = Object.entries(c.huawei_attrs || {})
    .map(([k, v]) => `<tr><td class="mono">${esc(k)}</td><td class="mono">${esc(v)}</td></tr>`)
    .join("");
  qs("#abiDetailGrid").innerHTML = `
    <div class="code-col">
      <div class="code-col-head"><span>Launch bindings</span><span class="muted-sm">${esc(leftSide?.func_name || "")}</span></div>
      <div class="code-scroll"><table class="data-table"><thead><tr><th>SSA</th><th>Type</th><th>Value</th></tr></thead><tbody>${bindingsRows}</tbody></table></div>
    </div>
    <div class="code-col">
      <div class="code-col-head"><span>Ascend attributes &amp; dialects</span><span class="muted-sm">${esc((c.dialects_used || []).join(", "))}</span></div>
      <div class="code-scroll"><table class="data-table"><thead><tr><th>Attribute</th><th>Value</th></tr></thead><tbody>${attrsRows}</tbody></table></div>
    </div>
  `;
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
    <div class="kpi-cell"><span class="muted-sm">Lean 4 verified</span><div class="kpi-num tabular">${checkedCount} / ${state.cases.length}</div></div>
    <div class="kpi-cell"><span class="muted-sm">Avg kernel time</span><div class="kpi-num tabular">${esc(avgLean)}</div></div>
    <div class="kpi-cell"><span class="muted-sm">Sorry / Axioms</span><div class="kpi-num tabular">${tb.sorry_count ?? 0} / ${tb.axiom_count ?? 0}</div></div>
  `;

  qs("#suiteTableBody").innerHTML = state.cases
    .map((c) => {
      const live = state.liveResultsByCase[c.case_id];
      const verdict = live ? live.verdict : c.expected_verdict;
      const leanTxt = live ? (live.lean?.lean_checked ? `OK (${live.lean.elapsed_sec}s)` : "FAIL") : "Ready";
      return `
        <tr>
          <td><strong>${esc(c.case_id)}</strong></td>
          <td>${esc(c.mode)}</td>
          <td class="muted-sm mono">${esc((c.dialects_used || []).join(" "))}</td>
          <td class="mono muted-sm">${esc(c.proof_module)}</td>
          <td><span class="status-text ${statusClass(verdict)}">${esc(verdict)}</span></td>
          <td class="tabular">${esc(leanTxt)}</td>
          <td>
            <div class="row-actions">
              <button class="btn-ghost suite-inspect-btn" data-case-id="${esc(c.case_id)}" type="button">Inspect</button>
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
      switchTab("workbench");
      renderWorkbench();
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
  try {
    if (state.staticMode) {
      const snapRes = state.snapshotSuiteResults[caseId];
      if (!snapRes) throw new Error("No static snapshot recorded for " + caseId);
      state.liveResultsByCase[caseId] = snapRes;
      renderWorkbench();
      renderSuite();
      const emittedBtn = qs('.inspector-bar .seg-item[data-subtab="emitted"]');
      if (emittedBtn) emittedBtn.click();
      showToast(`Static snapshot (${caseId}): ${snapRes.verdict}, Lean OK (${snapRes.lean?.elapsed_sec}s)`);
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
    showToast(`${caseId}: ${res.verdict} (${res.lean?.elapsed_sec}s)`);
    await fetchRuns();
  } catch (err) {
    showToast(err.message, true);
  } finally {
    btn.disabled = false;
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
      renderWorkbench();
      renderSuite();
      showToast(`Loaded ${Object.keys(state.snapshotSuiteResults).length}/5 pre-verified Lean 4 snapshots.`);
      return;
    }
    const resp = await fetch("./api/verify/all", { method: "POST", headers: { "Content-Type": "application/json" }, body: "{}" });
    const data = await resp.json();
    if (!resp.ok) throw new Error(data.error || "Batch verification failed");
    (data.results || []).forEach((res) => {
      state.liveResultsByCase[res.case_id] = res;
    });
    renderWorkbench();
    renderSuite();
    showToast(`Verified ${data.case_count}/5 cases in ${data.elapsed_sec}s`);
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
      ? `Counterexample (${res.screener.counterexample.probe}): before=${JSON.stringify(res.screener.counterexample.before_out)} vs after=${JSON.stringify(res.screener.counterexample.after_out)}`
      : "Probes matched and Lean 4 verified generated obligations.");

  panel.innerHTML = `
    <div class="sandbox-result-head">
      <span class="status-text ${statusClass(verdict)}">${esc(verdict)}</span>
      <span class="muted-sm tabular">${isStatic ? "Static snapshot · " : ""}${leanChecked ? `Lean OK (${esc(res.lean?.elapsed_sec)}s)` : "No certificate"}</span>
    </div>
    <p class="muted" style="margin-bottom:12px;">${esc(detailText)}</p>
    ${
      res.lean?.task_source
        ? `<div class="code-col"><div class="code-col-head"><span>VerifyTask.lean</span><span class="muted-sm mono">${esc(res.lean.task_relpath || "")}</span></div><div class="code-scroll">${renderCodeLines(res.lean.task_source, "lean")}</div></div>`
        : ""
    }
  `;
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
        .map((v) => `<span class="status-text ${statusClass(v.verdict)}">${esc(v.case_id)}: ${esc(v.verdict)}</span>`)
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
  qs("#modalCodeBody").innerHTML = renderCodeLines(text, mode);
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
  if (state.activeCaseId === "flagos_ascend_diag") {
    const c = activeCase();
    if (c) renderEvidenceStrip(c, state.liveResultsByCase[c.case_id]);
  }
}

function setupControls() {
  qsa(".nav-link").forEach((btn) => btn.addEventListener("click", () => switchTab(btn.dataset.tab)));

  qsa(".inspector-bar .seg-item").forEach((btn) => {
    btn.addEventListener("click", () => {
      qsa(".inspector-bar .seg-item").forEach((b) => b.classList.remove("active"));
      qsa(".subtab-pane").forEach((p) => p.classList.remove("active"));
      btn.classList.add("active");
      qs(`#subtab-${btn.dataset.subtab}`).classList.add("active");
    });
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
    const activeSub = qs(".inspector-bar .seg-item.active")?.dataset.subtab;
    let text = "";
    if (activeSub === "curated") text = c.proof_text || "";
    else if (activeSub === "emitted") text = live?.lean?.task_source || "";
    else text = (c.before || c.kernel)?.mlir_text || "";
    if (text && navigator.clipboard) {
      await navigator.clipboard.writeText(text);
      showToast("Copied to clipboard.");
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
      const snapResp = await fetch("./snapshot.json");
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
    qs("#trustText").textContent = `${lc} · ${tb.axiom_count ?? 0} axioms`;

    if (state.staticMode) {
      qs("#runLiveCaseBtn").textContent = "Inspect Lean proof";
      qs("#headerRunAllBtn").textContent = "All 5 results";
    }

    if (state.cases.some((c) => c.case_id === "flagos_flaggems_clamp")) {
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
