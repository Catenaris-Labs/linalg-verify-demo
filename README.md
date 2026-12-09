<p align="left">
  <a href="https://catenaris.ai/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/catenaris-full-white.svg" />
      <source media="(prefers-color-scheme: light)" srcset="assets/catenaris-full-ink.svg" />
      <img src="assets/catenaris-full-ink.svg" alt="Catenaris" width="168" />
    </picture>
  </a>
</p>

# Linalg + Huawei Ascend Formal Verification Workbench

**Live Interactive Demo:** https://catenaris-labs.github.io/linalg-verify-demo/ · **Catenaris Homepage:** https://catenaris.ai/

Machine-checked formal verification workbench for **MLIR Linalg** kernels lowered through Huawei Ascend's FlagTree (`--triton-to-linalg-incubated`) compiler pipeline on real **FlagOS / FlagGems** operators. Powered by **pure Lean 4.23.0** (`0 sorry`, `0 custom axioms`, zero Mathlib dependencies) with a zero-dependency Python web workbench and bounded evaluator.

- Jump directly to cases in the browser:
  [FlagGems Clamp (`NaN` bug caught)](https://catenaris-labs.github.io/linalg-verify-demo/?case=flagos_flaggems_clamp) ·
  [Ascend 2D Diagonal (bounds + OOB)](https://catenaris-labs.github.io/linalg-verify-demo/?case=flagos_ascend_diag) ·
  [FlagGems Add (`x + y = x + y · 1`)](https://catenaris-labs.github.io/linalg-verify-demo/?case=flagos_flaggems_add)

---

## Workbench Preview

### 1. Real Compiler Bug Caught on `FlagGems Clamp` (`NaN` vs Finite Inputs)

![FlagGems Clamp NaN divergence and MLIR diff](assets/workbench-clamp.png)

*Ascend `arith.maxnumf`/`arith.minnumf` lowering replaces `NaN` with `-0.5`, whereas the original `cmpf une` + `select` preserves `NaN`; at the same time, Lean 4 proves both kernels identical across every finite number in `[-0.5, 0.5]`.*

### 2. Parametric Bounds Proof & `%c128` OOB Detection on `Ascend 2D Diagonal`

![Ascend 2D Diagonal strided memory bounds](assets/workbench-diag.png)

*Interactive `6 × 10` strided memory layout showing tail guards keeping all diagonal reads within capacity (`max addr 55 < 60`) while catching the unguarded `%c128` control kernel reading address `66` out of bounds.*

---

## FlagOS Ascend Verification Suite

| Case | Mode | Verdict | Verified Property | Lean Proof Module |
| --- | --- | --- | --- | --- |
| `flagos_flaggems_clamp` | `pair` | `COUNTEREXAMPLE_OUTPUT_DIFF` | `NaN` drops to `-0.5` on Ascend; finite `QVal` inputs equal | `LinalgVerify.Proofs.FlagOSClamp` |
| `flagos_ascend_diag` | `single_spec` | `SAFE_AND_SPEC_EQUIVALENT` | Parametric 2D strided bounds + `diagSpec`; catches `%c128` addr `66` OOB | `LinalgVerify.Proofs.FlagOSDiagAscend` |
| `flagos_flaggems_add` | `pair` | `SAFE_AND_EQUIVALENT` | `x + y = x + y * sitofp(1)` across `FVal` & `MemRef` bounds | `LinalgVerify.Proofs.FlagOSAdd` |
| `flagos_flaggems_abs` | `pair` | `SAFE_AND_EQUIVALENT` | Structural `math.absf` equivalence & tail bounds | `LinalgVerify.Proofs.FlagOSAbs` |
| `flagos_flaggems_sub` | `pair` | `SAFE_AND_EQUIVALENT` | `x - y = x - y * sitofp(1)` across `FVal` & `MemRef` bounds | `LinalgVerify.Proofs.FlagOSSub` |

---

## How Verification Works

1. **`Lean Check` (`VerifyTask.lean`)**: Automatically translates the full parsed MLIR Linalg kernels into Lean 4 and runs concrete probe stores + MemRef bounds checks via `by decide` (also runs live on edits in the Sandbox).
2. **`Theorem` (`lean/semantics/LinalgVerify/Proofs/*.lean`)**: Machine-checked universal proofs over arbitrary symbolic inputs (`∀ x y : FVal`, `∀ q : QVal`, or arbitrary valid 2D matrix shapes) with `0 sorry` and `0` custom axioms.

---

## Quickstart (Local Live Lean 4)

Requires **Lean 4.23.0** (`lake`) and **Python 3.10+** (standard library only):

```bash
# 1. Build the pure Lean 4.23.0 semantics & proofs library
lake build

# 2. Verify all 5 FlagOS Ascend cases end-to-end
python3 -B tools/verify_demo.py --all

# 3. Launch the interactive local workbench (live Lean 4 + Sandbox)
python3 -B tools/workbench.py --port 8765
# Open http://127.0.0.1:8765

# 4. Run unit, API, and static export tests
python3 -B -m unittest discover -s tests -v

# 5. Re-export static GitHub Pages bundle from tools/ui/ into docs/
python3 -B tools/export_static_demo.py --out docs
```

---

## Repository Structure

```text
.
├── assets/          # Catenaris brand marks (light/dark SVG) & README screenshots
├── cases/           # 5 FlagOS Huawei Ascend .linalg.mlir cases & SHA-256 manifests
├── frontend/        # Strict MLIR Linalg parser & Ascend launch ABI binder
├── lean/            # Pure Lean 4.23.0 semantics (Values, Memory, SmallStep, Denotational) & Proofs/
├── python/          # Bounded MemRef/Tensor evaluator & standalone VerifyTask.lean emitter
├── specs/           # Architecture and formal semantics documentation
├── tests/           # End-to-end Lean, HTTP workbench, and static export tests
├── tools/           # CLI runner, workbench server, exporter, and UI source (tools/ui/)
└── docs/            # GitHub Pages static bundle generated from tools/ui/ + snapshot.json
```
