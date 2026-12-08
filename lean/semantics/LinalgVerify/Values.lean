/-!
  Core scalar and floating-point / special-value domain for MLIR Linalg + Huawei Ascend.
  Tracks exact finite rationals (`QVal`) plus IEEE-754 special values (`nan`, `posInf`, `negInf`)
  and exact `arith.cmpf` / `arith.maxnumf` / `arith.minnumf` semantics.
-/

namespace LinalgVerify

/-- Rational number represented cleanly without forcing complex gcd proof obligations.
    Equality for mathematical verification is defined by cross-multiplication (`QVal.equiv`),
    while `FVal.ofInt` uses denominator `1`. -/
structure QVal where
  num : Int
  den : Nat := 1
  den_pos : 0 < den := by decide
  deriving Repr, DecidableEq

namespace QVal

def ofInt (n : Int) : QVal :=
  { num := n, den := 1, den_pos := by decide }

def half : QVal :=
  { num := 1, den := 2, den_pos := by decide }

def negHalf : QVal :=
  { num := -1, den := 2, den_pos := by decide }

def equiv (a b : QVal) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def beq (a b : QVal) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

def blt (a b : QVal) : Bool :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def ble (a b : QVal) : Bool :=
  a.num * (b.den : Int) <= b.num * (a.den : Int)

def bgt (a b : QVal) : Bool :=
  blt b a

def add (a b : QVal) : QVal :=
  { num := a.num * (b.den : Int) + b.num * (a.den : Int)
  , den := a.den * b.den
  , den_pos := Nat.mul_pos a.den_pos b.den_pos }

def sub (a b : QVal) : QVal :=
  { num := a.num * (b.den : Int) - b.num * (a.den : Int)
  , den := a.den * b.den
  , den_pos := Nat.mul_pos a.den_pos b.den_pos }

def mul (a b : QVal) : QVal :=
  { num := a.num * b.num
  , den := a.den * b.den
  , den_pos := Nat.mul_pos a.den_pos b.den_pos }

def abs (a : QVal) : QVal :=
  { num := Int.natAbs a.num
  , den := a.den
  , den_pos := a.den_pos }

def neg (a : QVal) : QVal :=
  { num := -a.num
  , den := a.den
  , den_pos := a.den_pos }

@[simp] theorem mul_one (a : QVal) : mul a (ofInt 1) = a := by
  cases a
  simp [mul, ofInt]

@[simp] theorem one_mul (a : QVal) : mul (ofInt 1) a = a := by
  cases a
  simp [mul, ofInt]

theorem beq_iff_equiv (a b : QVal) : beq a b = true ↔ equiv a b := by
  simp [beq, equiv]

theorem le_trans_cross {a b c : QVal}
    (hab : a.num * (b.den : Int) ≤ b.num * (a.den : Int))
    (hbc : b.num * (c.den : Int) ≤ c.num * (b.den : Int)) :
    a.num * (c.den : Int) ≤ c.num * (a.den : Int) := by
  have hpa : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hpb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  have hpc : (0 : Int) < c.den := Int.natCast_pos.mpr c.den_pos
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hpc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hpa)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have e2 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
    Int.mul_right_comm _ _ _
  have e3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have h_mul : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    omega
  exact Int.le_of_mul_le_mul_right h_mul hpb

end QVal

/-- Extended floating-point model tracking finite rationals and IEEE-754 special values. -/
inductive FVal where
  | finite (q : QVal)
  | nan
  | posInf
  | negInf
  deriving Repr, DecidableEq

namespace FVal

def ofInt (n : Int) : FVal := .finite (QVal.ofInt n)
def zero : FVal := ofInt 0
def one : FVal := ofInt 1

def isFinite : FVal → Bool
  | .finite _ => true
  | _ => false

def isNaN : FVal → Bool
  | .nan => true
  | _ => false

def beq : FVal → FVal → Bool
  | .finite a, .finite b => QVal.beq a b
  | .nan, .nan => true
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | _, _ => false

def equiv : FVal → FVal → Prop
  | .finite a, .finite b => QVal.equiv a b
  | .nan, .nan => True
  | .posInf, .posInf => True
  | .negInf, .negInf => True
  | _, _ => False

theorem beq_true_iff_equiv (a b : FVal) : beq a b = true ↔ equiv a b := by
  cases a <;> cases b <;> simp [beq, equiv, QVal.beq, QVal.equiv]

def neg : FVal → FVal
  | .finite q => .finite q.neg
  | .nan => .nan
  | .posInf => .negInf
  | .negInf => .posInf

def abs : FVal → FVal
  | .finite q => .finite q.abs
  | .nan => .nan
  | .posInf => .posInf
  | .negInf => .posInf

def add : FVal → FVal → FVal
  | .nan, _ | _, .nan => .nan
  | .posInf, .negInf | .negInf, .posInf => .nan
  | .posInf, _ | _, .posInf => .posInf
  | .negInf, _ | _, .negInf => .negInf
  | .finite a, .finite b => .finite (QVal.add a b)

def sub (a b : FVal) : FVal :=
  add a (neg b)

def mul : FVal → FVal → FVal
  | .nan, _ | _, .nan => .nan
  | .posInf, .posInf | .negInf, .negInf => .posInf
  | .posInf, .negInf | .negInf, .posInf => .negInf
  | .posInf, .finite q | .finite q, .posInf =>
      if q.num == 0 then .nan else if q.num > 0 then .posInf else .negInf
  | .negInf, .finite q | .finite q, .negInf =>
      if q.num == 0 then .nan else if q.num > 0 then .negInf else .posInf
  | .finite a, .finite b => .finite (QVal.mul a b)

def cmpOgt : FVal → FVal → Bool
  | .finite a, .finite b => QVal.bgt a b
  | .posInf, .finite _ | .posInf, .negInf => true
  | .finite _, .negInf => true
  | _, _ => false

def cmpOlt : FVal → FVal → Bool
  | .finite a, .finite b => QVal.blt a b
  | .negInf, .finite _ | .negInf, .posInf => true
  | .finite _, .posInf => true
  | _, _ => false

/-- Ordered/unordered not-equal (`arith.cmpf une`): true iff NaN on either side or values differ. -/
def cmpUne : FVal → FVal → Bool
  | .nan, _ | _, .nan => true
  | .finite a, .finite b => !QVal.beq a b
  | .posInf, .posInf => false
  | .negInf, .negInf => false
  | _, _ => true

def select (c : Bool) (t f : FVal) : FVal :=
  if c then t else f

/-- IEEE-754 `maxnum` (`arith.maxnumf`): if one side is NaN and the other is not, returns non-NaN. -/
def maxnum : FVal → FVal → FVal
  | .nan, y => y
  | x, .nan => x
  | .posInf, _ | _, .posInf => .posInf
  | .negInf, y => y
  | x, .negInf => x
  | .finite a, .finite b => if QVal.blt a b then .finite b else .finite a

/-- IEEE-754 `minnum` (`arith.minnumf`): if one side is NaN and the other is not, returns non-NaN. -/
def minnum : FVal → FVal → FVal
  | .nan, y => y
  | x, .nan => x
  | .negInf, _ | _, .negInf => .negInf
  | .posInf, y => y
  | x, .posInf => x
  | .finite a, .finite b => if QVal.blt a b then .finite a else .finite b

@[simp] theorem mul_one (x : FVal) : mul x one = x := by
  cases x with
  | finite q => simp [mul, one, ofInt]
  | nan => rfl
  | posInf => simp [mul, one, ofInt, QVal.ofInt]
  | negInf => simp [mul, one, ofInt, QVal.ofInt]

@[simp] theorem one_mul (x : FVal) : mul one x = x := by
  cases x with
  | finite q => simp [mul, one, ofInt]
  | nan => rfl
  | posInf => simp [mul, one, ofInt, QVal.ofInt]
  | negInf => simp [mul, one, ofInt, QVal.ofInt]

/-- FlagGems `before` clamp semantics: `cmpf une` propagates NaN (`x.isNaN -> out = x`). -/
def clampSelect (lo hi x : FVal) : FVal :=
  let c1 := cmpOgt x lo || cmpUne x x
  let v1 := select c1 x lo
  let c2 := cmpOlt v1 hi || cmpUne v1 v1
  select c2 v1 hi

/-- FlagGems `after` clamp semantics: `arith.maxnumf` / `arith.minnumf` drops NaN to `[lo, hi]`. -/
def clampMaxMinNum (lo hi x : FVal) : FVal :=
  minnum hi (maxnum lo x)

theorem clamp_nan_ne (lo hi : QVal) :
    clampSelect (.finite lo) (.finite hi) .nan = .nan ∧
    clampMaxMinNum (.finite lo) (.finite hi) .nan = minnum (.finite hi) (.finite lo) := by
  simp [clampSelect, clampMaxMinNum, cmpOgt, cmpOlt, cmpUne, select, maxnum]

theorem clamp_finite_equiv (lo hi x : QVal) (hle : QVal.ble lo hi = true) :
    equiv (clampSelect (.finite lo) (.finite hi) (.finite x))
          (clampMaxMinNum (.finite lo) (.finite hi) (.finite x)) := by
  have hle' : lo.num * (hi.den : Int) ≤ hi.num * (lo.den : Int) := by
    simpa [QVal.ble] using hle
  simp only [clampSelect, clampMaxMinNum, cmpOgt, cmpOlt, cmpUne, select, maxnum, minnum,
    QVal.bgt, QVal.blt, QVal.beq]
  by_cases h1 : lo.num * (x.den : Int) < x.num * (lo.den : Int)
  · by_cases h3 : x.num * (hi.den : Int) < hi.num * (x.den : Int)
    · have h4 : ¬ hi.num * (x.den : Int) < x.num * (hi.den : Int) := by omega
      simp [h1, h3, h4, equiv, QVal.equiv]
    · by_cases h4 : hi.num * (x.den : Int) < x.num * (hi.den : Int)
      · simp [h1, h3, h4, equiv, QVal.equiv]
      · have heq : x.num * (hi.den : Int) = hi.num * (x.den : Int) := by omega
        simp [h1, equiv, QVal.equiv, heq]
  · by_cases h2 : x.num * (lo.den : Int) < lo.num * (x.den : Int)
    · have h5 : ¬ hi.num * (lo.den : Int) < lo.num * (hi.den : Int) := by omega
      by_cases h6 : lo.num * (hi.den : Int) < hi.num * (lo.den : Int)
      · simp [h1, h5, h6, equiv, QVal.equiv]
      · have heq : lo.num * (hi.den : Int) = hi.num * (lo.den : Int) := by omega
        simp [h1, equiv, QVal.equiv, heq]
    · have heq_x_lo : x.num * (lo.den : Int) = lo.num * (x.den : Int) := by omega
      have h5 : ¬ hi.num * (lo.den : Int) < lo.num * (hi.den : Int) := by omega
      by_cases h3 : x.num * (hi.den : Int) < hi.num * (x.den : Int)
      · have h7 : lo.num * (hi.den : Int) < hi.num * (lo.den : Int) := by
          have h_pos_x : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos
          have h_pos_lo : (0 : Int) < lo.den := Int.natCast_pos.mpr lo.den_pos
          have h_lo_le_x : lo.num * (x.den : Int) ≤ x.num * (lo.den : Int) := by omega
          have ha : lo.num * (hi.den : Int) * (x.den : Int) = lo.num * (x.den : Int) * (hi.den : Int) :=
            Int.mul_right_comm _ _ _
          have hb : x.num * (hi.den : Int) * (lo.den : Int) < hi.num * (x.den : Int) * (lo.den : Int) :=
            Int.mul_lt_mul_of_pos_right h3 h_pos_lo
          have hc : hi.num * (lo.den : Int) * (x.den : Int) = hi.num * (x.den : Int) * (lo.den : Int) :=
            Int.mul_right_comm _ _ _
          have hd : x.num * (lo.den : Int) * (hi.den : Int) = x.num * (hi.den : Int) * (lo.den : Int) :=
            Int.mul_right_comm _ _ _
          have he : lo.num * (x.den : Int) * (hi.den : Int) ≤ x.num * (lo.den : Int) * (hi.den : Int) :=
            Int.mul_le_mul_of_nonneg_right h_lo_le_x (Int.le_of_lt (Int.natCast_pos.mpr hi.den_pos))
          have hlt : lo.num * (hi.den : Int) * (x.den : Int) < hi.num * (lo.den : Int) * (x.den : Int) := by
            omega
          exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt h_pos_x)
        simp [h5, h7, equiv, QVal.equiv, heq_x_lo]
      · have h_x_le_hi : x.num * (hi.den : Int) ≤ hi.num * (x.den : Int) :=
          QVal.le_trans_cross (by omega) hle'
        have heq_x_hi : x.num * (hi.den : Int) = hi.num * (x.den : Int) := by omega
        have h_pos_x : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos
        have h_eq_mul : lo.num * (hi.den : Int) * (x.den : Int) = hi.num * (lo.den : Int) * (x.den : Int) := by
          calc lo.num * (hi.den : Int) * (x.den : Int)
              = lo.num * (x.den : Int) * (hi.den : Int) := Int.mul_right_comm _ _ _
            _ = x.num * (lo.den : Int) * (hi.den : Int) := by rw [← heq_x_lo]
            _ = x.num * (hi.den : Int) * (lo.den : Int) := Int.mul_right_comm _ _ _
            _ = hi.num * (x.den : Int) * (lo.den : Int) := by rw [heq_x_hi]
            _ = hi.num * (lo.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
        have heq_lo_hi : lo.num * (hi.den : Int) = hi.num * (lo.den : Int) :=
          Int.eq_of_mul_eq_mul_right (Int.ne_of_gt h_pos_x) h_eq_mul
        simp [equiv, QVal.equiv, heq_x_lo, heq_lo_hi]

end FVal

/-- Unified runtime scalar element value. -/
inductive ElemVal where
  | f32 (v : FVal)
  | i32 (v : Int)
  | i64 (v : Int)
  | idx (v : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

/-- Pure value-domain tensor (`tensor<sizes x dtype>`). -/
structure TensorVal where
  shape : List Nat
  data : List ElemVal
  deriving Repr, DecidableEq

end LinalgVerify
