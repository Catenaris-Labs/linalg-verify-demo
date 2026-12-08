/-
  Machine-checked Lean 4 proof for `flagos_flaggems_clamp` (Huawei Ascend MLIR Linalg IR).
  Proves TWO complementary results:
    1. Concrete IEEE-754 counterexample (`NaN` input): `before` preserves `NaN` (`cmpf une` + `select`),
       whereas `after` drops `NaN` via `arith.maxnumf`/`arith.minnumf` and returns `-0.5`.
    2. Universal finite-input equivalence: for ALL finite rational inputs `x0, x1, x2`,
       `before` and `after` produce mathematically equivalent outputs in `[-0.5, 0.5]`.
-/

import LinalgVerify.Denotational

namespace LinalgVerify.Proofs.FlagOSClamp

def clampBeforeOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x0),
   .f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x1),
   .f32 (FVal.clampSelect (.finite QVal.negHalf) (.finite QVal.half) x2)]

def clampAfterOut (x0 x1 x2 : FVal) : List ElemVal :=
  [.f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x0),
   .f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x1),
   .f32 (FVal.clampMaxMinNum (.finite QVal.negHalf) (.finite QVal.half) x2)]

theorem nan_counterexample_diff :
    ¬ listEquiv (clampBeforeOut .nan FVal.zero FVal.zero)
                (clampAfterOut .nan FVal.zero FVal.zero) := by
  rw [← listBeq_true_iff_listEquiv]
  decide

theorem finite_inputs_equivalent (q0 q1 q2 : QVal) :
    listEquiv (clampBeforeOut (.finite q0) (.finite q1) (.finite q2))
              (clampAfterOut (.finite q0) (.finite q1) (.finite q2)) := by
  have hle : QVal.ble QVal.negHalf QVal.half = true := by decide
  refine ⟨FVal.clamp_finite_equiv _ _ q0 hle, ?_⟩
  refine ⟨FVal.clamp_finite_equiv _ _ q1 hle, ?_⟩
  exact ⟨FVal.clamp_finite_equiv _ _ q2 hle, trivial⟩

end LinalgVerify.Proofs.FlagOSClamp
