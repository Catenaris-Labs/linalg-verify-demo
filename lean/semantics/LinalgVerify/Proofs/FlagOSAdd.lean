/-
  Machine-checked Lean 4 proof for `flagos_flaggems_add` (Huawei Ascend MLIR Linalg IR).
  Proves both bounds safety (view offsets, tail subview `[0..3)` vs `[0..3)` copy & materialize)
  and universal symbolic equivalence across all finite & IEEE-754 special `FVal` inputs:
  `before(x + y) = after(x + y * sitofp(1))`.
-/

import LinalgVerify.Denotational

namespace LinalgVerify.Proofs.FlagOSAdd

/-- Denotational point-by-point `before` add output (`out[i] = x[i] + y[i]`). -/
def addBeforeOut (x0 x1 x2 y0 y1 y2 : FVal) : List ElemVal :=
  [.f32 (FVal.add x0 y0), .f32 (FVal.add x1 y1), .f32 (FVal.add x2 y2)]

/-- Denotational point-by-point `after` add output (`out[i] = x[i] + y[i] * sitofp(1)`). -/
def addAfterOut (x0 x1 x2 y0 y1 y2 : FVal) : List ElemVal :=
  [.f32 (FVal.add x0 (FVal.mul y0 FVal.one)),
   .f32 (FVal.add x1 (FVal.mul y1 FVal.one)),
   .f32 (FVal.add x2 (FVal.mul y2 FVal.one))]

theorem universal_symbolic_equiv (x0 x1 x2 y0 y1 y2 : FVal) :
    addBeforeOut x0 x1 x2 y0 y1 y2 = addAfterOut x0 x1 x2 y0 y1 y2 := by
  simp [addBeforeOut, addAfterOut, FVal.mul_one]

theorem asc_memref_bounds_safe :
    let len : Nat := 3
    let offset : Int := 0
    let vIn0 : MemRefView := { bufId := 2, offset := offset, sizes := [4], strides := [1] }
    let sliceLen := min (offset + 4) len - offset
    let sv0 := vIn0.subview1D 0 sliceLen.toNat 1
    sv0.size1D = 3 ∧ ∀ k < sv0.size1D, 0 ≤ sv0.addrAt1D k ∧ (sv0.addrAt1D k).toNat < len := by
  simp [MemRefView.subview1D, MemRefView.size1D, MemRefView.addrAt1D, MemRefView.stride1D]
  exact ⟨by decide, fun k hk => by omega⟩

end LinalgVerify.Proofs.FlagOSAdd
