"use strict";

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

function normText(str) {
  return String(str ?? "").replace(/\r\n/g, "\n").trim();
}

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

function showToast(message, isError = false) {
  const el = qs("#toastBanner");
  el.textContent = message;
  el.className = isError ? "toast toast-error" : "toast";
  el.hidden = false;
  clearTimeout(showToast._timer);
  showToast._timer = setTimeout(() => {
    el.hidden = true;
  }, 5500);
}

function verdictPillClass(verdict) {
  if (!verdict) return "pill-subtle";
  if (verdict === "SAFE_AND_EQUIVALENT" || verdict === "SAFE_AND_SPEC_EQUIVALENT") return "pill-ok";
  if (verdict === "COUNTEREXAMPLE_OUTPUT_DIFF") return "pill-warn";
  if (verdict === "BOUNDS_VIOLATION" || verdict === "PARSE_ERROR") return "pill-danger";
  return "pill-info";
}

function verdictBoxClass(verdict) {
  if (verdict === "SAFE_AND_EQUIVALENT" || verdict === "SAFE_AND_SPEC_EQUIVALENT") return "verdict-ok";
  if (verdict === "COUNTEREXAMPLE_OUTPUT_DIFF") return "verdict-warn";
  if (verdict === "BOUNDS_VIOLATION" || verdict === "PARSE_ERROR") return "verdict-danger";
  return "verdict-pending";
}

function highlightLine(raw, mode = "mlir") {
  const safe = esc(raw);
  if (!safe.trim()) return " ";
  if (mode === "mlir" && /^\s*\/\//.test(raw)) {
    return `<span class="tok-com">${safe}</span>`;
  }
  if (mode === "lean" && /^\s*--/.test(raw)) {
    return `<span class="tok-com">${safe}</span>`;
  }
  let out = safe;
  out = out.replace(/(&quot;.*?&quot;)/g, '<span class="tok-str">$1</span>');
  if (mode === "mlir") {
    out = out.replace(/\b(func\.func|return|module|attributes|scf\.if|linalg\.fill|memref\.reinterpret_cast|memref\.alloc|memref\.subview|memref\.copy|bufferization\.to_tensor|bufferization\.materialize_in_destination|tensor\.empty|tensor\.extract_slice|arith\.[a-z_]+|math\.[a-z_]+)\b/g, '<span class="tok-op">$1</span>');
    out = out.replace(/(%[A-Za-z0-9_]+)/g, '<span class="tok-ssa">$1</span>');
    out = out.replace(/\b(memref&lt;[^&gt;]+&gt;|tensor&lt;[^&gt;]+&gt;|f32|i32|i64|i8|i1|index)\b/g, '<span class="tok-ty">$1</span>');
    out = out.replace(/(?<![A-Za-z0-9_])(-?\d+(?:\.\d+)?)\b/g, '<span class="tok-num">$1</span>');
  } else {
    out = out.replace(/\b(import|open|namespace|end|def|abbrev|theorem|lemma|structure|inductive|match|with|by|let|if|then|else|fun|set_option)\b/g, '<span class="tok-kw">$1</span>');
    out = out.replace(/\b(decide|omega|simp|exact|have|rw|KernelFunc|Env|BufferStore|ExecState|MemRefView|ElemVal|FVal|QVal|denoteOutput|diagSpec|listBeq)\b/g, '<span class="tok-op">$1</span>');
    out = out.replace(/\b(\.[A-Za-z0-9_]+)\b/g, '<span class="tok-ty">$1</span>');
  }
  return out;
}

function renderCodeLines(text, mode = "mlir", diffSet = null, diffClass = "") {
  const lines = (text || "").split("\n");
  return lines
    .map((line, idx) => {
      const cls = diffSet && diffSet.has(idx) ? `code-line ${diffClass}` : "code-line";
      return `<div class="${cls}"><span class="ln">${idx + 1}</span><span class="lc">${highlightLine(line, mode)}</span></div>`;
    })
    .join("");
}

function computeLineDiffSets(leftText, rightText) {
  const leftLines = (leftText || "").split("\n");
  const rightLines = (rightText || "").split("\n");
  const leftCounts = new Set(leftLines.map((s) => s.trim()));
  const rightCounts = new Set(rightLines.map((s) => s.trim()));
  const leftDiff = new Set();
  const rightDiff = new Set();
  leftLines.forEach((l, i) => {
    if (l.trim() && !rightCounts.has(l.trim())) leftDiff.add(i);
  });
  rightLines.forEach((r, i) => {
    if (r.trim() && !leftCounts.has(r.trim())) rightDiff.add(i);
  });
  return { leftDiff, rightDiff };
}

function setPipelineStage(stage, verdict = null, leanSec = null) {
  const order = ["parse", "screen", "emit", "lean"];
  const steps = qsa("#pipelineTracker .pipe-step");
  steps.forEach((el) => {
    el.className = "pipe-step";
  });
  if (!stage) {
    qs("#pipeLeanTiming").textContent = "0 sorry · 0 axiom";
    return;
  }
  if (stage === "running") {
    steps.forEach((el, idx) => {
      el.classList.add(idx === 3 ? "running" : "done");
    });
    qs("#pipeLeanTiming").textContent = "Running `lake env lean`...";
    return;
  }
  if (stage === "done") {
    steps.forEach((el, idx) => {
      if (idx === 3 && (verdict === "COUNTEREXAMPLE_OUTPUT_DIFF")) {
        el.classList.add("warn");
      } else if (idx === 3 && (verdict === "BOUNDS_VIOLATION" || verdict === "PARSE_ERROR")) {
        el.classList.add("fail");
      } else {
        el.classList.add("done");
      }
    });
    qs("#pipeLeanTiming").textContent = leanSec != null ? `Lean checked (${leanSec}s) · 0 sorry` : "Checked";
  } else {
    const idx = order.indexOf(stage);
    steps.forEach((el, i) => {
      if (i <= idx) el.classList.add("done");
    });
  }
}

function activeCase() {
  return state.cases.find((c) => c.case_id === state.activeCaseId) || state.cases[0];
}

function renderCaseRail() {
  const container = qs("#caseRail");
  container.innerHTML = state.cases
    .map((c) => {
      const live = state.liveResultsByCase[c.case_id];
      const verdict = live ? live.verdict : c.expected_verdict;
      const dotCls =
        verdict === "COUNTEREXAMPLE_OUTPUT_DIFF"
          ? "dot-warn"
          : verdict === "BOUNDS_VIOLATION"
            ? "dot-danger"
            : "dot-ok";
      const pillTxt = live ? (live.lean?.lean_checked ? "Lean OK" : "Lean FAIL") : c.story?.pitch_tag || c.mode;
      const activeCls = c.case_id === state.activeCaseId ? "active" : "";
      return `
        <button class="rail-card ${activeCls}" data-case-id="${esc(c.case_id)}" type="button">
          <div class="rail-card-top">
            <span><i class="dot ${dotCls}"></i> ${esc(c.mode)}</span>
            <span>${esc(pillTxt)}</span>
          </div>
          <strong>${esc(c.story?.title || c.case_id)}</strong>
          <small>${esc(c.story?.subtitle || c.description)}</small>
        </button>
      `;
    })
    .join("");

  qsa("#caseRail .rail-card").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.activeCaseId = btn.dataset.caseId;
      state.diagOobSimulated = false;
      renderWorkbench();
    });
  });
}

function renderDiagSvg() {
  const rows = 6;
  const cols = 10;
  const cellW = 54;
  const cellH = 30;
  const padX = 52;
  const padY = 26;
  const totalRows = state.diagOobSimulated ? 7 : 6;
  const svgH = padY + totalRows * cellH + 34;
  const cells = [];

  for (let r = 0; r < totalRows; r++) {
    cells.push(`<text x="10" y="${padY + r * cellH + 20}" fill="#64748b" font-size="11" font-family="monospace">r=${r}</text>`);
    for (let c = 0; c < cols; c++) {
      const addr = r * cols + c;
      const x = padX + c * cellW;
      const y = padY + r * cellH;
      const isOobRow = r >= 6;
      const isSafeDiag = r === c && r < 6;
      const isOobDiagHit = state.diagOobSimulated && r === 6 && c === 6;

      let fill = "rgba(148,163,184,0.08)";
      let stroke = "rgba(148,163,184,0.22)";
      let textFill = "#94a3b8";
      if (isSafeDiag) {
        fill = "rgba(16,185,129,0.22)";
        stroke = "#10b981";
        textFill = "#34d399";
      } else if (isOobDiagHit) {
        fill = "rgba(239,68,68,0.34)";
        stroke = "#ef4444";
        textFill = "#fecaca";
      } else if (isOobRow) {
        fill = "rgba(239,68,68,0.08)";
        stroke = "rgba(239,68,68,0.35)";
        textFill = "#f87171";
      }
      cells.push(
        `<g>
          <rect x="${x}" y="${y}" width="${cellW - 4}" height="${cellH - 4}" rx="5" fill="${fill}" stroke="${stroke}" stroke-width="${isSafeDiag || isOobDiagHit ? 1.8 : 1}" />
          <text x="${x + (cellW - 4) / 2}" y="${y + 18}" text-anchor="middle" fill="${textFill}" font-size="11" font-family="monospace">${addr}</text>
        </g>`
      );
    }
  }
  const footerNote = state.diagOobSimulated
    ? "OOB TRIGGERED: unguarded k=6 computes offset = 6 * (10 + 1) = 66 >= capacity 60 -> .outOfBounds"
    : "SAFE GUARD: diagSliceLen = min(rows, cols) = 6 bounds indices to {0, 11, 22, 33, 44, 55} < 60";
  const footerColor = state.diagOobSimulated ? "#ef4444" : "#10b981";
  cells.push(`<text x="${padX}" y="${padY + totalRows * cellH + 18}" fill="${footerColor}" font-size="11.5" font-weight="700" font-family="monospace">${esc(footerNote)}</text>`);
  return `<svg class="diag-svg" viewBox="0 0 608 ${svgH}" xmlns="http://www.w3.org/2000/svg">${cells.join("")}</svg>`;
}

function renderEvidenceStage(c, live) {
  const container = qs("#evidenceStage");
  if (c.case_id === "flagos_flaggems_clamp") {
    const cx = live?.screener?.counterexample || {
      probe: "special_nan",
      inputs: { input0: ["nan", "0.0", "0.0"] },
      before_out: ["nan", "0.0", "0.0"],
      after_out: ["-0.5", "0.0", "0.0"],
    };
    container.innerHTML = `
      <article class="glass evidence-card">
        <div class="evidence-head">
          <h3>IEEE-754 Counterexample Witness</h3>
          <span class="pill pill-warn">COUNTEREXAMPLE_OUTPUT_DIFF</span>
        </div>
        <p class="hero-subtitle" style="margin-bottom:12px;">
          FlagGems original lowers <code>tl.where</code> to <code>arith.cmpf une + arith.select</code> (preserving NaN), whereas Ascend lowering emits <code>arith.maxnumf / minnumf</code> which drops NaN to <code>-0.5</code>.
        </p>
        <div class="witness-split">
          <div class="witness-box">
            <label>Input Probe (${esc(cx.probe)})</label>
            <div>${esc(JSON.stringify(cx.inputs.input0 || cx.inputs))}</div>
          </div>
          <div class="witness-box diff-before">
            <label>Before (cmpf une + select)</label>
            <div>${esc(JSON.stringify(cx.before_out))}</div>
          </div>
          <div class="witness-box diff-after">
            <label>After (maxnumf / minnumf)</label>
            <div>${esc(JSON.stringify(cx.after_out))}</div>
          </div>
        </div>
      </article>
      <article class="glass evidence-card">
        <div class="evidence-head">
          <h3>Conditional Equivalence Certificate</h3>
          <span class="pill pill-ok">Proved ∀ q0 q1 q2 : QVal</span>
        </div>
        <p class="hero-subtitle">
          Even though NaN diverges, Lean 4 constructively proves via <code>FlagOSClamp.finite_inputs_equivalent</code> that for all finite rational inputs, both kernels produce indistinguishable clamped values in <code>[-0.5, 0.5]</code>.
        </p>
        <div class="formula-box">theorem finite_inputs_equivalent (q0 q1 q2 : QVal) :<br/>  listEquiv (clampBeforeOut (.finite q0) (.finite q1) (.finite q2))<br/>            (clampAfterOut  (.finite q0) (.finite q1) (.finite q2))</div>
      </article>
    `;
    return;
  }

  if (c.case_id === "flagos_ascend_diag") {
    const oobInfo = live?.screener?.oob_control || {
      ok: false,
      error: "memref.copy(src): buffer 'input0' address 66 out of bounds [0, 60)",
    };
    container.innerHTML = `
      <article class="glass evidence-card evidence-card-full">
        <div class="evidence-head">
          <div>
            <h3>Interactive 2D-to-1D Strided Memory Access Map (6 × 10 Matrix, cap = 60)</h3>
            <small class="mono-dim">memref.reinterpret_cast %arg2 to offset: [%22], sizes: [128], strides: [11]</small>
          </div>
          <button id="toggleDiagOobBtn" class="btn btn-sm ${state.diagOobSimulated ? "btn-danger-outline" : "btn-warn-outline"}" type="button">
            ${state.diagOobSimulated ? "✓ Showing Safe Kernel (Click to Hide OOB)" : "⚠ Simulate Tail-Block OOB Bug (%c128)"}
          </button>
        </div>
        <div class="svg-wrap">${renderDiagSvg()}</div>
        <div class="witness-split" style="margin-top:12px;">
          <div class="witness-box">
            <label>Spec Verification (diagSpec)</label>
            <div>output0 = [100, 111, 122, 133, 144, 155]</div>
          </div>
          <div class="witness-box diff-after">
            <label>OOB Control Result</label>
            <div>${esc(oobInfo.error || "Out of bounds caught")}</div>
          </div>
          <div class="witness-box">
            <label>Parametric Lean Theorem</label>
            <div>∀ R C S pidx k, C ≤ S → k &lt; diagSliceLen → addr &lt; R * S</div>
          </div>
        </div>
      </article>
    `;
    qs("#toggleDiagOobBtn").addEventListener("click", () => {
      state.diagOobSimulated = !state.diagOobSimulated;
      renderEvidenceStage(c, live);
    });
    return;
  }

  const probes = live?.screener?.probes || [];
  const probesHtml = probes.length
    ? `<table class="probe-table">
        <thead><tr><th>Probe</th><th>Before Out</th><th>After Out</th><th>Match</th></tr></thead>
        <tbody>${probes
          .map(
            (p) =>
              `<tr><td>${esc(p.probe)}</td><td>${esc(JSON.stringify(p.before_out))}</td><td>${esc(JSON.stringify(p.after_out))}</td><td>${p.equal ? "✓ Equal" : "✗ Diff"}</td></tr>`
          )
          .join("")}</tbody>
      </table>`
    : `<p class="hero-subtitle">Click <strong>Verify Live in Lean 4</strong> to execute bounded IEEE/rational probes and kernel-check the generated Lean certificate.</p>`;

  container.innerHTML = `
    <article class="glass evidence-card">
      <div class="evidence-head">
        <h3>Execution &amp; IEEE-754 Probe Results</h3>
        <span class="pill pill-ok">${live ? esc(live.verdict) : esc(c.expected_verdict)}</span>
      </div>
      ${probesHtml}
    </article>
    <article class="glass evidence-card">
      <div class="evidence-head">
        <h3>Universal Symbolic Equivalence Proof</h3>
        <span class="pill pill-info">${esc(c.proof_module)}</span>
      </div>
      <p class="hero-subtitle">${esc(c.story?.story || c.description)}</p>
      <div class="formula-box">Lean Module: ${esc(c.proof_module)}<br/>Checked Theorems: ${esc((c.curated_theorems || []).join(", "))}</div>
    </article>
  `;
}

function renderWorkbench() {
  const c = activeCase();
  if (!c) return;
  const live = state.liveResultsByCase[c.case_id];
  renderCaseRail();

  qs("#heroStoryTag").textContent = c.story?.pitch_tag || c.mode;
  qs("#heroModeBadge").textContent = `mode: ${c.mode}`;
  qs("#heroOriginBadge").textContent = c.origin;
  qs("#heroTitle").textContent = c.story?.title || c.case_id;
  qs("#heroDesc").textContent = c.story?.story || c.description;

  const verdict = live ? live.verdict : null;
  const vBox = qs("#heroVerdictBox");
  vBox.className = `verdict-box ${verdict ? verdictBoxClass(verdict) : "verdict-pending"}`;
  qs("#heroVerdictText").textContent = live ? verdict : `Expected: ${c.expected_verdict}`;
  qs("#heroTimingText").textContent = live
    ? `Lean ${live.lean?.lean_checked ? "OK" : "FAIL"} in ${live.lean?.elapsed_sec}s · ${live.dialects_used.length} dialects`
    : "Click button below for live Lean 4 check";

  const attrs = c.huawei_attrs || {};
  qs("#heroAscendChips").innerHTML = [
    `SyncBlockLockArgIdx=${attrs.SyncBlockLockArgIdx ?? "-"}`,
    `WorkspaceArgIdx=${attrs.WorkspaceArgIdx ?? "-"}`,
    `mix_mode="${attrs.mix_mode ?? "-"}"`,
    `parallel_mode="${attrs.parallel_mode ?? "-"}"`,
  ]
    .map((txt) => `<span class="chip">${esc(txt)}</span>`)
    .join("");

  qs("#heroDialectChips").innerHTML = (c.dialects_used || [])
    .map((d) => `<span class="pill pill-subtle">${esc(d)}</span>`)
    .join("");

  if (live) {
    setPipelineStage("done", live.verdict, live.lean?.elapsed_sec);
  } else {
    setPipelineStage(null);
  }

  renderEvidenceStage(c, live);

  // Diff pane
  const leftSide = c.before || c.kernel;
  const rightSide = c.after || c.oob_control;
  qs("#leftPaneTitle").textContent = leftSide ? leftSide.label : "Side A";
  qs("#leftPaneMeta").textContent = leftSide ? `${leftSide.func_name} · ${leftSide.op_count} ops` : "";
  qs("#rightPaneTitle").textContent = rightSide ? rightSide.label : "Side B";
  qs("#rightPaneMeta").textContent = rightSide ? `${rightSide.func_name} · ${rightSide.op_count} ops` : "";

  const leftText = leftSide ? leftSide.mlir_text : "";
  const rightText = rightSide ? rightSide.mlir_text : "";
  const { leftDiff, rightDiff } = computeLineDiffSets(leftText, rightText);
  qs("#diffMeta").innerHTML = `<span>Side-by-side real FlagTree Ascend MLIR comparison</span><span class="mono-dim">${leftDiff.size} left / ${rightDiff.size} right differing lines highlighted</span>`;
  qs("#leftCodeView").innerHTML = renderCodeLines(leftText, "mlir", leftDiff, "line-del");
  qs("#rightCodeView").innerHTML = renderCodeLines(rightText, "mlir", rightDiff, "line-add");

  // Emitted VerifyTask.lean pane
  if (live?.lean?.task_source) {
    qs("#emittedFilePath").textContent = live.lean.task_relpath || live.lean.lean_task_file || "VerifyTask.lean";
    qs("#emittedStatusPill").textContent = live.lean.lean_checked ? `Lean OK (${live.lean.elapsed_sec}s)` : "Lean FAIL";
    qs("#emittedStatusPill").className = `pill ${live.lean.lean_checked ? "pill-ok" : "pill-danger"}`;
    qs("#emittedCodeView").innerHTML = renderCodeLines(live.lean.task_source, "lean");
  } else {
    qs("#emittedFilePath").textContent = "Run live verification to generate and inspect VerifyTask.lean";
    qs("#emittedStatusPill").textContent = "Not emitted yet";
    qs("#emittedStatusPill").className = "pill pill-subtle";
    qs("#emittedCodeView").innerHTML = renderCodeLines("-- Click 'Verify Live in Lean 4' above to emit and check VerifyTask.lean for this case.", "lean");
  }

  // Curated proof pane
  qs("#curatedFilePath").textContent = c.proof_path || c.proof_module;
  qs("#curatedTheoremBadges").innerHTML = (c.curated_theorems || [])
    .map((t) => `<span class="chip">${esc(t)}</span>`)
    .join("");
  qs("#curatedCodeView").innerHTML = renderCodeLines(c.proof_text || "", "lean");

  // ABI & Probes detail tab
  const bindingsRows = (leftSide?.bindings || [])
    .map((b) => `<tr><td>${esc(b.ssa)}</td><td>${esc(b.kind)}</td><td>${esc(b.detail)}</td></tr>`)
    .join("");
  qs("#probesDetailGrid").innerHTML = `
    <div class="code-pane">
      <div class="code-pane-head"><span>Ascend Launch ABI Bindings (${esc(leftSide?.func_name || "")})</span></div>
      <div class="code-scroll"><table class="probe-table"><thead><tr><th>SSA</th><th>Kind</th><th>Binding</th></tr></thead><tbody>${bindingsRows}</tbody></table></div>
    </div>
    <div class="code-pane">
      <div class="code-pane-head"><span>Live Screener &amp; Lean Summary JSON</span></div>
      <div class="code-scroll" style="padding:12px;"><pre style="margin:0;white-space:pre-wrap;">${esc(JSON.stringify(live || { status: "not_run_yet", buffers: c.buffers }, null, 2))}</pre></div>
    </div>
  `;
}

function renderSuite() {
  const tb = state.overview?.trust_base || {};
  const liveList = Object.values(state.liveResultsByCase);
  const checkedCount = liveList.filter((r) => r.lean?.lean_checked).length;
  const avgLean = liveList.length
    ? (liveList.reduce((acc, r) => acc + (r.lean?.elapsed_sec || 0), 0) / liveList.length).toFixed(2) + "s"
    : "~0.5s";

  qs("#kpiGrid").innerHTML = `
    <div class="glass kpi-card"><small>FlagOS Ascend Cases</small><div class="kpi-val">${state.cases.length}</div><span class="mono-dim">Lowered via FlagTree</span></div>
    <div class="glass kpi-card"><small>Live Lean 4 Checked</small><div class="kpi-val">${checkedCount} / ${state.cases.length}</div><span class="mono-dim">Avg kernel check: ${esc(avgLean)}</span></div>
    <div class="glass kpi-card"><small>Real Defects Caught</small><div class="kpi-val">2</div><span class="mono-dim">clamp NaN diff + diag OOB</span></div>
    <div class="glass kpi-card"><small>Trusted Kernel Base</small><div class="kpi-val">${tb.sorry_count ?? 0} / ${tb.axiom_count ?? 0}</div><span class="mono-dim">${esc(tb.lean_toolchain || "lean4:v4.23.0")}</span></div>
  `;

  qs("#suiteTableBody").innerHTML = state.cases
    .map((c) => {
      const live = state.liveResultsByCase[c.case_id];
      const verdict = live ? live.verdict : c.expected_verdict;
      const leanTxt = live ? (live.lean?.lean_checked ? `OK (${live.lean.elapsed_sec}s)` : "FAIL") : "Ready";
      return `
        <tr>
          <td><strong>${esc(c.case_id)}</strong><br/><small class="mono-dim">${esc(c.story?.title || "")}</small></td>
          <td><span class="pill pill-subtle">${esc(c.mode)}</span></td>
          <td><div class="chip-list">${(c.dialects_used || []).map((d) => `<span class="chip">${esc(d)}</span>`).join("")}</div></td>
          <td><code>${esc(c.proof_module)}</code></td>
          <td><span class="pill ${verdictPillClass(verdict)}">${esc(verdict)}</span></td>
          <td><span class="pill ${live?.lean?.lean_checked ? "pill-ok" : "pill-subtle"}">${esc(leanTxt)}</span></td>
          <td>
            <div style="display:flex;gap:6px;">
              <button class="btn btn-sm suite-inspect-btn" data-case-id="${esc(c.case_id)}" type="button">Inspect</button>
              <button class="btn btn-sm btn-accent-outline suite-run-btn" data-case-id="${esc(c.case_id)}" type="button">▶ Verify</button>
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
    .map((c) => `<option value="${esc(c.case_id)}">${esc(c.case_id)} — ${esc(c.story?.title || c.mode)}</option>`)
    .join("");
  sel.addEventListener("change", () => loadSandboxTemplate(sel.value));
  loadSandboxTemplate(sel.value);

  qs("#presetResetBtn").addEventListener("click", () => loadSandboxTemplate(sel.value));

  qs("#presetBreakAddBtn").addEventListener("click", () => {
    sel.value = "flagos_flaggems_add";
    loadSandboxTemplate("flagos_flaggems_add");
    qs("#sandboxRightInput").value = qs("#sandboxRightInput").value.replace("arith.addf", "arith.subf");
    showToast("Injected semantic bug: replaced arith.addf with arith.subf in After IR.");
  });

  qs("#presetOobDiagBtn").addEventListener("click", () => {
    sel.value = "flagos_ascend_diag";
    loadSandboxTemplate("flagos_ascend_diag");
    const c = state.cases.find((x) => x.case_id === "flagos_ascend_diag");
    if (c?.oob_control?.mlir_text) {
      qs("#sandboxLeftInput").value = c.oob_control.mlir_text;
      showToast("Loaded tail-block OOB mutation (%16 -> %c128 unguarded slice).");
    }
  });

  qs("#presetUnknownOpBtn").addEventListener("click", () => {
    const cur = qs("#sandboxLeftInput").value;
    qs("#sandboxLeftInput").value = cur.replace("return", "    hivm.unsupported_dma_barrier %arg0 : memref<?xi8>\n    return");
    showToast("Injected unknown hivm.* op to demonstrate sound parser rejection.");
  });

  qs("#sandboxVerifyBtn").addEventListener("click", verifyCustomSandbox);
}

async function verifySingleLive(caseId) {
  const btn = qs("#runLiveCaseBtn");
  btn.disabled = true;
  setPipelineStage("running");
  try {
    if (state.staticMode) {
      await new Promise((r) => setTimeout(r, 320));
      const snapRes = state.snapshotSuiteResults[caseId];
      if (!snapRes) throw new Error("No static snapshot recorded for " + caseId);
      state.liveResultsByCase[caseId] = snapRes;
      renderWorkbench();
      renderSuite();
      showToast(`Static Snapshot (${caseId}): ${snapRes.verdict} — pre-verified by Lean 4.23.0 (${snapRes.lean?.elapsed_sec}s). Run workbench.py locally for live re-check.`);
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
    showToast(`Verified ${caseId}: ${res.verdict} (Lean ${res.lean?.lean_checked ? "OK" : "FAIL"} in ${res.lean?.elapsed_sec}s)`);
    await fetchRuns();
  } catch (err) {
    setPipelineStage(null);
    showToast(err.message, true);
  } finally {
    btn.disabled = false;
  }
}

async function verifyAllLive() {
  const btns = [qs("#headerRunAllBtn"), qs("#suiteRunAllBtn")].filter(Boolean);
  btns.forEach((b) => (b.disabled = true));
  setPipelineStage("running");
  try {
    if (state.staticMode) {
      await new Promise((r) => setTimeout(r, 400));
      Object.entries(state.snapshotSuiteResults).forEach(([cid, res]) => {
        state.liveResultsByCase[cid] = res;
      });
      renderWorkbench();
      renderSuite();
      showToast(`Static Snapshot: loaded ${Object.keys(state.snapshotSuiteResults).length}/5 pre-verified Lean 4.23.0 results.`);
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
    showToast(`Full suite completed (${data.case_count}/5 cases) in ${data.elapsed_sec}s — all_passed=${data.all_passed}`);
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
      : "All probes matched and Lean 4 kernel verified generated obligations.");

  panel.innerHTML = `
    <div class="evidence-head">
      <div>
        <span class="eyebrow">${isStatic ? "Pre-verified Static Snapshot Result" : "Live Custom Verification Result"}</span>
        <h3><span class="pill ${verdictPillClass(verdict)}">${esc(verdict)}</span></h3>
      </div>
      <span class="pill ${leanChecked ? "pill-ok" : "pill-danger"}">
        ${leanChecked ? `Lean 4 Kernel Confirmed (${esc(res.lean?.elapsed_sec)}s)` : "No Lean Certificate"}
      </span>
    </div>
    <p class="hero-subtitle" style="margin-bottom:12px;">${esc(detailText)}</p>
    ${
      res.lean?.task_source
        ? `<div class="code-pane"><div class="code-pane-head"><span>Generated VerifyTask.lean</span><span class="mono-dim">${esc(res.lean.task_relpath || "")}</span></div><div class="code-scroll">${renderCodeLines(res.lean.task_source, "lean")}</div></div>`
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
        showToast(`Matched pre-verified static sandbox preset: ${match.label}`);
      } else {
        const panel = qs("#sandboxResultPanel");
        panel.hidden = false;
        panel.innerHTML = `
          <div class="evidence-head">
            <div>
              <span class="eyebrow">Static GitHub Pages Preview Notice</span>
              <h3><span class="pill pill-info">LOCAL BACKEND REQUIRED FOR ARBITRARY EDITS</span></h3>
            </div>
          </div>
          <p class="hero-subtitle">
            GitHub Pages serves static HTML/JS only. Use the <strong>Pitch Demo Mutations</strong> presets above (Reset Clean, Break addf → subf, Inject diag %c128 OOB, Inject unknown hivm.op) to inspect real pre-verified Lean 4 outputs inline, or launch <code>python3 tools/workbench.py --port 8765</code> locally to compile arbitrary custom MLIR live.
          </p>
        `;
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
    qs("#runsDirLabel").textContent = state.staticMode
      ? `Static Snapshot Archive · ${state.runsDirLabel}`
      : `Persisted under ${state.runsDirLabel}`;
  }
  const container = qs("#receiptsList");
  if (!state.runs.length) {
    container.innerHTML = `<div class="glass evidence-card"><p class="hero-subtitle">No interactive workbench runs recorded yet. Run a live verification or suite check to create immutable receipts.</p></div>`;
    return;
  }
  container.innerHTML = state.runs
    .map((r) => {
      const verdictBadges = (r.verdicts || [])
        .map((v) => `<span class="pill ${verdictPillClass(v.verdict)}">${esc(v.case_id)}: ${esc(v.verdict)}</span>`)
        .join("");
      const fileBtns = (r.files || [])
        .map(
          (f) =>
            `<button class="btn btn-sm receipt-file-btn" data-run-id="${esc(r.run_id)}" data-file="${esc(f)}" type="button">${esc(f)}</button>`
        )
        .join("");
      return `
        <article class="glass receipt-card">
          <div>
            <strong>${esc(r.run_id)}</strong>
            <div class="mono-dim">${esc(r.timestamp_utc || "")} · kind=${esc(r.run_kind)} · ${esc(r.elapsed_sec ?? "-")}s</div>
            <div class="chip-list" style="margin-top:8px;">${verdictBadges}</div>
          </div>
          <div class="receipt-files">${fileBtns}</div>
        </article>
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
    const blob = new Blob([text], { type: "text/plain;charset=utf-8" });
    dlHref = URL.createObjectURL(blob);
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
  qsa(".nav-btn").forEach((b) => b.classList.toggle("active", b.dataset.tab === tabId));
  qsa(".tab-panel").forEach((p) => p.classList.toggle("active", p.id === `tab-${tabId}`));
}

function setupControls() {
  qsa(".nav-btn").forEach((btn) => {
    btn.addEventListener("click", () => switchTab(btn.dataset.tab));
  });

  qsa(".seg-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      qsa(".seg-btn").forEach((b) => b.classList.remove("active"));
      qsa(".subtab-pane").forEach((p) => p.classList.remove("active"));
      btn.classList.add("active");
      qs(`#subtab-${btn.dataset.subtab}`).classList.add("active");
    });
  });

  qs("#themeToggle").addEventListener("click", () => {
    const html = document.documentElement;
    const next = html.dataset.theme === "dark" ? "light" : "dark";
    html.dataset.theme = next;
    localStorage.setItem("catenaris_theme", next);
  });

  const savedTheme = localStorage.getItem("catenaris_theme");
  if (savedTheme === "light" || savedTheme === "dark") {
    document.documentElement.dataset.theme = savedTheme;
  }

  qs("#runLiveCaseBtn").addEventListener("click", () => verifySingleLive(state.activeCaseId));
  qs("#headerRunAllBtn").addEventListener("click", verifyAllLive);
  qs("#suiteRunAllBtn").addEventListener("click", verifyAllLive);
  qs("#refreshRunsBtn").addEventListener("click", fetchRuns);
  qs("#modalCloseBtn").addEventListener("click", () => qs("#fileModal").close());

  qs("#copyCurrentCodeBtn").addEventListener("click", async () => {
    const c = activeCase();
    const live = state.liveResultsByCase[c.case_id];
    const activeSub = qs(".seg-btn.active")?.dataset.subtab;
    let text = "";
    if (activeSub === "curated") text = c.proof_text || "";
    else if (activeSub === "emitted") text = live?.lean?.task_source || "";
    else text = (c.before || c.kernel)?.mlir_text || "";
    if (text && navigator.clipboard) {
      await navigator.clipboard.writeText(text);
      showToast("Copied active snippet to clipboard.");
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
      state.runsDirLabel = snap.runs_dir_label || "Pre-verified GitHub Pages Snapshot";
    }

    const tb = state.overview.trust_base || {};
    const modePrefix = state.staticMode ? "Static Snapshot · " : "";
    qs("#trustText").textContent = `${modePrefix}${tb.lean_toolchain || "lean4"} · ${tb.sorry_count ?? 0} sorry · ${tb.axiom_count ?? 0} axiom`;

    if (state.staticMode) {
      qs("#runLiveCaseBtn").textContent = "▶ View Pre-verified Lean 4 Check";
      qs("#headerRunAllBtn").textContent = "Suite Snapshot (5/5)";
      qs("#suiteRunAllBtn").textContent = "▶ Show All 5 Pre-verified";
      qs("#sandboxVerifyBtn").textContent = "▶ Check Preset Snapshot";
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
