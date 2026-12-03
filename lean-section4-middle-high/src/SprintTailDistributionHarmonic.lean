import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace UnifiedSievePilot

/-- The exact harmonic tail substitution behind the polynomial weight in (4). -/
theorem tail_cosh_log_shift_square {length kappa : ℝ} (lengthPositive : 0 < length)
    (kappaPositive : 0 < kappa) :
    (Real.cosh (Real.log (kappa * length)) - 1) / length =
      kappa / 2 * (1 - 1 / (kappa * length)) ^ 2 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (mul_pos kappaPositive lengthPositive)]
  field_simp <;> ring

private theorem tail_positive_linear_growth {anchor displacement : ℝ} (anchorPositive : 0 < anchor) :
    anchor + displacement ≤ anchor * Real.exp (displacement / anchor) := by
  have bound := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (displacement / anchor)) anchorPositive.le
  have identity : anchor * (displacement / anchor + 1) = anchor + displacement := by
    field_simp <;> ring
  simpa only [identity] using bound

/-- Direct real-domain left-endpoint transport for the harmonic tail.
It avoids finding the global power-exponential maximum of (4). -/
theorem tail_shifted_square_cubic_decay_at_left {anchor length shift rate : ℝ}
    (anchorPositive : 0 < anchor) (lengthLower : anchor ≤ length)
    (shiftBelow : shift < anchor) (rateLower : 1 / anchor + 2 / (anchor - shift) ≤ rate) :
    (length * (length - shift) ^ 2) * Real.exp (-rate * length) ≤
      (anchor * (anchor - shift) ^ 2) * Real.exp (-rate * anchor) := by
  have lengthPositive := anchorPositive.trans_le lengthLower
  have gapPositive := sub_pos.mpr shiftBelow
  have laterGapPositive := gapPositive.trans_le (sub_le_sub_right lengthLower shift)
  have lengthGrowth : length ≤ anchor * Real.exp ((length - anchor) / anchor) := by
    convert tail_positive_linear_growth (displacement := length - anchor) anchorPositive using 1 <;> ring
  have gapGrowth : length - shift ≤ (anchor - shift) *
      Real.exp ((length - anchor) / (anchor - shift)) := by
    convert tail_positive_linear_growth (displacement := length - anchor) gapPositive using 1 <;> ring
  have polynomial := mul_le_mul lengthGrowth (pow_le_pow_left₀ laterGapPositive.le gapGrowth 2)
    (sq_nonneg (length - shift)) (by positivity)
  have coefficients := mul_le_mul_of_nonneg_right rateLower (sub_nonneg.mpr lengthLower)
  have exponent : (length - anchor) / anchor +
      ((length - anchor) / (anchor - shift) + (length - anchor) / (anchor - shift)) +
      -rate * length ≤ -rate * anchor := by
    have rearranged : (length - anchor) / anchor +
        ((length - anchor) / (anchor - shift) + (length - anchor) / (anchor - shift)) +
        -rate * length = (1 / anchor + 2 / (anchor - shift)) * (length - anchor) - rate * length := by
      ring
    calc
      _ = (1 / anchor + 2 / (anchor - shift)) * (length - anchor) - rate * length := rearranged
      _ ≤ rate * (length - anchor) - rate * length := sub_le_sub_right coefficients _
      _ = _ := by ring
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right polynomial (Real.exp_pos _).le
    _ = (anchor * (anchor - shift) ^ 2) *
        Real.exp ((length - anchor) / anchor + ((length - anchor) / (anchor - shift) +
          (length - anchor) / (anchor - shift)) + -rate * length) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by positivity)

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_cosh_log_shift_square
#print axioms UnifiedSievePilot.tail_shifted_square_cubic_decay_at_left
