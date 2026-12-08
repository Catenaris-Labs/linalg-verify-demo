# Semantics and Proof Ledger

## Value Domain (`LinalgVerify.Values`)

Scalars and tensor elements avoid floating-point axioms by modeling numbers constructively inside Lean 4.23.0:

- `QVal`: Exact rationals `(num : Int, den : Nat)` with `0 < den`, equivalence defined cross-multiplicatively ($a.\text{num} \cdot b.\text{den} = b.\text{num} \cdot a.\text{den}$).
- `FVal`: Extended floating domain `.finite (q : QVal) | .posInf | .negInf | .nan`.
- `ElemVal`: Element sum type `.f32 FVal | .i32 Int | .i64 Int | .idx Int | .bool Bool`.

IEEE-754 operations distinguish exact propagation semantics from num-preferring operations:

- `FVal.cmpOgt`, `FVal.cmpOlt`, `FVal.cmpUne`: Strictly follow ordered/unordered comparison rules so `.cmpUne x x = true` iff `x = .nan`.
- `FVal.clampSelect lo hi x`: Models `arith.cmpf ogt/olt/une` + `arith.ori` + `arith.select`, preserving `.nan`.
- `FVal.clampMaxMinNum lo hi x`: Models `arith.maxnumf` followed by `arith.minnumf`, returning `lo` (e.g., `-0.5`) when `x = .nan` while agreeing with `clampSelect` on every finite rational (`FVal.clamp_finite_equiv`).

## Dual Memory & Tensor Semantics (`LinalgVerify.Memory`, `LinalgVerify.SmallStep`)

`MemRefView` represents strided views explicitly as `(bufId, offset, sizes, strides)`, rather than flat raw pointers. For 1D access index $k \in [0, \text{size1D}(v))$:

$$
\text{addrAt1D}(v, k) = v.\text{offset} + k \cdot v.\text{stride1D}
$$

- `MemRefView.subview1D` composes offsets and strides: $\text{offset}' = v.\text{offset} + \text{subOff} \cdot v.\text{stride1D}$ and $\text{stride}' = \text{subStride} \cdot v.\text{stride1D}$.
- `MemRefView.checkIndicesBounds` structurally verifies $0 \le \text{addrAt1D}(v, k) < \text{cap}$ before every `memref.copy`, `bufferization.to_tensor`, `linalg.fill`, and `bufferization.materialize_in_destination`, raising `.outOfBounds` on violation.
- `execStmt` / `execStmts` are defined using structural recursion (including nested structural recursion on `scf.if` bodies) with zero `partial` definitions and zero opaque string parsers, enabling both kernel-checked `decide` reductions and symbolic reasoning.

## Denotational Equivalence & Specifications (`LinalgVerify.Denotational`)

- `denoteOutput k initEnv initStore outBufId`: Runs `runKernel` and extracts `outBufId` from the resulting `BufferStore`.
- `PairEquivAt kBefore kAfter envB envA store0 outBufId`: Both sides terminate cleanly on `store0` and agree elementwise under `listEquiv` (which lifts `FVal.equiv` and exact integer equality).
- `PairCounterexampleAt`: Both sides execute safely on `store0` yet $\neg \text{listEquiv outB outA}$.
- `diagSpec mat rows cols stride outLen`: Reference specification for 2D-to-1D strided diagonal extraction:

$$
\text{diagSpec}(\text{mat}, R, C, S, L)[i] =
\begin{cases}
\text{mat}[i \cdot (S + 1)] & \text{if } i < R \land i < C \\
0 & \text{otherwise}
\end{cases}
$$

## Checked Lean 4 Proof Inventory

All Lean modules compile under `leanprover/lean4:v4.23.0` with zero `sorry` and zero custom `axiom` declarations.

| Case ID | Verdict Model | Emitted Concrete Checks (`VerifyTask.lean`) | Curated Symbolic / Parametric Lean Theorems (`LinalgVerify.Proofs.*`) |
|---|---|---|---|
| `flagos_flaggems_add` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSAdd.universal_symbolic_equiv` (all $x, y \in \text{FVal}$), `FlagOSAdd.asc_memref_bounds_safe` |
| `flagos_flaggems_abs` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSAbs.universal_symbolic_equiv` (all $x \in \text{FVal}$) |
| `flagos_flaggems_sub` | `SAFE_AND_EQUIVALENT` | `emitted_finite_probe_equiv` | `FlagOSSub.universal_symbolic_equiv` (all $x, y \in \text{FVal}$) |
| `flagos_flaggems_clamp` | `COUNTEREXAMPLE_OUTPUT_DIFF` | `emitted_finite_probe_equiv`, `emitted_nan_probe_diff` | `FlagOSClamp.nan_counterexample_diff`, `FlagOSClamp.finite_inputs_equivalent` (all finite `q0 q1 q2 : QVal`) |
| `flagos_ascend_diag` | `SAFE_AND_SPEC_EQUIVALENT` + OOB control | `emitted_diag_safe_and_matches_spec`, `emitted_diag_oob_caught` | `FlagOSDiagAscend.parametric_diag_read_in_bounds` ($\forall R, C, S, \text{pidx}, k$ with $C \le S$), `FlagOSDiagAscend.unguarded_c128_oob_witness` |
