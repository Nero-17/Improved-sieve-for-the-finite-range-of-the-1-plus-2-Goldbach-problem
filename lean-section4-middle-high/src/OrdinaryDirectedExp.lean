import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace UnifiedSievePilot

/-- Bound `exp argument` with an exact rational Taylor sum evaluated at
`argument / scale` and raised to the integer power `scale`. -/
def ordinaryRationalExp (argument : ℚ) (scale terms : ℕ) : ℚ × ℚ :=
  let reduced := argument / scale
  let series := ∑ k ∈ Finset.range terms, reduced ^ k / k.factorial
  (series ^ scale, (series + reduced ^ terms * (terms + 1) / ((terms.factorial : ℚ) * terms)) ^ scale)

theorem ordinaryRationalExp_sound {argument : ℚ} {scale terms : ℕ}
    (argumentNonnegative : 0 ≤ argument) (argumentBound : argument ≤ scale)
    (scalePositive : 0 < scale) (termsPositive : 0 < terms) :
    let interval := ordinaryRationalExp argument scale terms
    (interval.1 : ℝ) ≤ Real.exp (argument : ℝ) ∧ Real.exp (argument : ℝ) ≤ (interval.2 : ℝ) := by
  dsimp only [ordinaryRationalExp]
  push_cast [Rat.cast_sum]
  have scaleReal : (0 : ℝ) < scale := Nat.cast_pos.mpr scalePositive
  have reducedNonnegative : 0 ≤ (argument : ℝ) / scale := div_nonneg (by exact_mod_cast argumentNonnegative) scaleReal.le
  have reducedBound : (argument : ℝ) / scale ≤ 1 := (div_le_one scaleReal).2 (by exact_mod_cast argumentBound)
  have powerIdentity : Real.exp (argument : ℝ) = (Real.exp ((argument : ℝ) / scale)) ^ scale := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ scaleReal.ne']
  rw [powerIdentity]
  have seriesLower := Real.sum_le_exp_of_nonneg reducedNonnegative terms
  have seriesUpper := Real.exp_bound' reducedNonnegative reducedBound termsPositive
  constructor
  · exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) seriesLower scale
  · exact pow_le_pow_left₀ (Real.exp_pos _).le seriesUpper scale

/-- Integer band endpoints extracted by comparing the two exact rational
exponential enclosures against adjacent integers. -/
theorem ordinaryRationalExp_natFloor {argument : ℚ} {scale terms index : ℕ}
    (argumentNonnegative : 0 ≤ argument) (argumentBound : argument ≤ scale)
    (scalePositive : 0 < scale) (termsPositive : 0 < terms)
    (floorLower : (index : ℚ) ≤ (ordinaryRationalExp argument scale terms).1)
    (floorUpper : (ordinaryRationalExp argument scale terms).2 < (index : ℚ) + 1) :
    ⌊Real.exp (argument : ℝ)⌋₊ = index := by
  have expNonnegative := (Real.exp_pos (argument : ℝ)).le
  have sound := ordinaryRationalExp_sound argumentNonnegative argumentBound scalePositive termsPositive
  have lower : (index : ℝ) ≤ Real.exp (argument : ℝ) :=
    (show (index : ℝ) ≤ ((ordinaryRationalExp argument scale terms).1 : ℝ) by exact_mod_cast floorLower).trans sound.1
  have upper : Real.exp (argument : ℝ) < ((index + 1 : ℕ) : ℝ) := sound.2.trans_lt (by exact_mod_cast floorUpper)
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt expNonnegative).mpr upper))
    ((Nat.le_floor_iff expNonnegative).mpr lower)

#print axioms ordinaryRationalExp_sound
#print axioms ordinaryRationalExp_natFloor

end UnifiedSievePilot
