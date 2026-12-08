/-
  Denotational semantics & equivalence predicates for comparing MLIR Linalg kernel pairs
  and checking single-kernel mathematical specifications.
-/

import LinalgVerify.SmallStep

namespace LinalgVerify

/-- Compare two element lists using IEEE-aware `FVal.equiv` on `f32` and exact equality on ints. -/
def elemEquiv : ElemVal → ElemVal → Prop
  | .f32 a, .f32 b => FVal.equiv a b
  | a, b => a = b

def listEquiv : List ElemVal → List ElemVal → Prop
  | [], [] => True
  | x :: xs, y :: ys => elemEquiv x y ∧ listEquiv xs ys
  | _, _ => False

def listBeq : List ElemVal → List ElemVal → Bool
  | [], [] => true
  | .f32 a :: xs, .f32 b :: ys => FVal.beq a b && listBeq xs ys
  | x :: xs, y :: ys => (x == y) && listBeq xs ys
  | _, _ => false

theorem listBeq_true_iff_listEquiv (xs ys : List ElemVal) :
    listBeq xs ys = true ↔ listEquiv xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [listBeq, listEquiv]
  | cons x xs ih =>
      cases ys with
      | nil => simp [listBeq, listEquiv]
      | cons y ys =>
          cases x <;> cases y <;>
            simp [listBeq, listEquiv, elemEquiv, FVal.beq_true_iff_equiv, ih, Bool.and_eq_true]

/-- Denotational output extraction for a single output buffer after running `runKernel`. -/
def denoteOutput (k : KernelFunc) (initEnv : Env) (initStore : BufferStore) (outBufId : BufId) :
    Except VerifyError (List ElemVal) := do
  let store' ← runKernel k initEnv initStore
  match store'.find? outBufId with
  | some vals => .ok vals
  | none => .error (.unknownBuffer outBufId)

/-- Equivalence specification for a pair of kernels on an output buffer. -/
def PairEquivAt (kBefore kAfter : KernelFunc)
    (envB envA : Env) (store0 : BufferStore) (outBufId : BufId) : Prop :=
  ∃ outB outA,
    denoteOutput kBefore envB store0 outBufId = .ok outB ∧
    denoteOutput kAfter envA store0 outBufId = .ok outA ∧
    listEquiv outB outA

/-- Concrete counterexample witness where both sides execute safely yet produce unequal outputs. -/
def PairCounterexampleAt (kBefore kAfter : KernelFunc)
    (envB envA : Env) (store0 : BufferStore) (outBufId : BufId) : Prop :=
  ∃ outB outA,
    denoteOutput kBefore envB store0 outBufId = .ok outB ∧
    denoteOutput kAfter envA store0 outBufId = .ok outA ∧
    ¬ listEquiv outB outA

/-- Reference 2D-to-1D strided diagonal extraction specification. -/
def diagSpec (mat : List Int) (rows cols stride outLen : Nat) : List Int :=
  (List.range outLen).map fun i =>
    if i < rows ∧ i < cols then
      let idx := i * (stride + 1)
      match mat[idx]? with
      | some v => v
      | none => 0
    else 0

end LinalgVerify
