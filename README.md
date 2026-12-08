# Linalg + Huawei Ascend Formal Verification Workbench

**Live Interactive Static Demo (GitHub Pages):** https://catenaris-labs.github.io/linalg-verify-demo/

Formal verification workbench for **MLIR Linalg** kernels lowered through Huawei Ascend's FlagTree (`--triton-to-linalg-incubated`) pipeline on real **FlagOS / FlagGems** operators, powered by **pure Lean 4.23.0** (`0 sorry`, `0 custom axioms`, zero Mathlib dependencies) and a zero-dependency Python web UI & bounded evaluator.

## Highlights

- **Huawei Ascend ABI & Attribute Modeling**: Parses `SyncBlockLockArgIdx`, `WorkspaceArgIdx`, `mix_mode`, `parallel_mode`, `global_kernel`, `tt.divisibility`, `tt.tensor_kind`, `hivm.unlikely_condition` markers, and trailing `[grid_xyz, pid_xyz]` launch arguments.
- **Dual-Track Verification**:
  - **Two-Sided Equivalence (`pair`)**: Catches IEEE-754 special-value divergence (real FlagGems `clamp`: `cmpf une + select` preserving `NaN` vs `maxnumf/minnumf` returning `-0.5`) while proving finite equivalence across all rationals `QVal`.
  - **Single-Kernel Memory Safety & Spec (`single_spec`)**: Proves 2D-to-1D strided `memref.reinterpret_cast` diagonal extraction matches `diagSpec`, links parametric arbitrary-shape bounds safety `parametric_diag_read_in_bounds`, and catches unguarded tail-block `%c128` out-of-bounds bugs (`address 66 >= 60`).
- **Interactive Pitch Web UI (`tools/workbench.py`)**: Live Lean 4 verification pipeline, side-by-side syntax-highlighted MLIR IR diff, interactive $6 \times 10$ strided memory SVG heatmap, live Custom IR Sandbox, and audit receipts.

## FlagOS Huawei Ascend Demo Cases

| Case ID | Mode | Verified Verdict | Highlight | Curated Lean Module |
|---|---|---|---|---|
| `flagos_flaggems_add` | `pair` | `SAFE_AND_EQUIVALENT` | Universal equivalence for `x + y` vs `x + y * sitofp(1)` | `LinalgVerify.Proofs.FlagOSAdd` |
| `flagos_flaggems_abs` | `pair` | `SAFE_AND_EQUIVALENT` | Structural `math.absf` equivalence & tail bounds | `LinalgVerify.Proofs.FlagOSAbs` |
| `flagos_flaggems_sub` | `pair` | `SAFE_AND_EQUIVALENT` | Universal equivalence for `x - y` vs `x - y * 1` | `LinalgVerify.Proofs.FlagOSSub` |
| `flagos_flaggems_clamp` | `pair` | `COUNTEREXAMPLE_OUTPUT_DIFF` | Captures real `NaN` divergence while proving finite `QVal` equivalence | `LinalgVerify.Proofs.FlagOSClamp` |
| `flagos_ascend_diag` | `single_spec` | `SAFE_AND_SPEC_EQUIVALENT` | Parametric 2D strided bounds proof + OOB `%c128` control caught | `LinalgVerify.Proofs.FlagOSDiagAscend` |

## Quickstart (Local Live Verification)

Requires **Lean 4.23.0** (`lake`) and **Python 3.10+** (standard library only):

```bash
# 1. Build the pure Lean 4.23.0 verification library
lake build

# 2. Verify all 5 FlagOS Ascend demo cases end-to-end
python3 -B tools/verify_demo.py --all

# 3. Launch the interactive Pitch Web Workbench (Live Lean 4 + Sandbox)
python3 -B tools/workbench.py --port 8765
# Open http://127.0.0.1:8765

# 4. Run unit, API, and static export tests
python3 -B -m unittest discover -s tests -v
```

## Exporting the Static GitHub Pages Bundle (`docs/`)

```bash
python3 -B tools/export_static_demo.py --out docs
```

When hosted statically on GitHub Pages without a Python/Lean backend, `docs/app.js` automatically detects the absence of `./api/overview` and loads `docs/snapshot.json` containing real pre-verified Lean 4.23.0 results, generated `VerifyTask.lean` proofs, and sandbox presets.

## Repository Layout

- `cases/` — FlagOS Huawei Ascend `.linalg.mlir` cases and `case.json` manifests (SHA-256 verified)
- `docs/` — Self-contained GitHub Pages static preview (`index.html`, `style.css`, `app.js`, `snapshot.json`)
- `frontend/` — Strict MLIR Linalg parser & Ascend launch ABI binder
- `lean/semantics/` — Pure Lean 4.23.0 semantics (`Values`, `Memory`, `Syntax`, `SmallStep`, `Denotational`) & `Proofs/`
- `python/` — Bounded MemRef/Tensor evaluator & standalone Lean 4 task emitter
- `specs/` — Architecture ([architecture.md](specs/architecture.md)) & formal semantics ([semantics.md](specs/semantics.md))
- `tests/` — Unit, HTTP workbench, and static export tests
- `tools/` — CLI runner (`verify_demo.py`), web server (`workbench.py`), and static snapshot exporter (`export_static_demo.py`)
