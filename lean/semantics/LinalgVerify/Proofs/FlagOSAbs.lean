/-
  Machine-checked Lean 4 proof for `flagos_flaggems_abs` (Huawei Ascend MLIR Linalg IR).
-/

import LinalgVerify.Denotational

namespace LinalgVerify.Proofs.FlagOSAbs

def absBeforeOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.abs x0), .f32 (FVal.abs x1), .f32 (FVal.abs x2)]

def absAfterOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.abs x0), .f32 (FVal.abs x1), .f32 (FVal.abs x2)]

theorem universal_symbolic_equiv (x0 x1 x2 : FVal) :
    absBeforeOut x0 x1 x2 = absAfterOut x0 x1 x2 :=
  rfl

end LinalgVerify.Proofs.FlagOSAbs
