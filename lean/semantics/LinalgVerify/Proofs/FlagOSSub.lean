/-
  Machine-checked Lean 4 proof for `flagos_flaggems_sub` (Huawei Ascend MLIR Linalg IR).
-/

import LinalgVerify.Denotational

namespace LinalgVerify.Proofs.FlagOSSub

def subBeforeOut (x0 x1 x2 y0 y1 y2 : FVal) : List ElemVal :=
  [.f32 (FVal.sub x0 y0), .f32 (FVal.sub x1 y1), .f32 (FVal.sub x2 y2)]

def subAfterOut (x0 x1 x2 y0 y1 y2 : FVal) : List ElemVal :=
  [.f32 (FVal.sub x0 (FVal.mul y0 FVal.one)),
   .f32 (FVal.sub x1 (FVal.mul y1 FVal.one)),
   .f32 (FVal.sub x2 (FVal.mul y2 FVal.one))]

theorem universal_symbolic_equiv (x0 x1 x2 y0 y1 y2 : FVal) :
    subBeforeOut x0 x1 x2 y0 y1 y2 = subAfterOut x0 x1 x2 y0 y1 y2 := by
  simp [subBeforeOut, subAfterOut, FVal.mul_one]

end LinalgVerify.Proofs.FlagOSSub
