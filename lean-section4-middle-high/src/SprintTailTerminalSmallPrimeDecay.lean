import SprintTailDistributionGrowth
import SprintTailDistributionHarmonic
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real Finset

noncomputable section

def sprintTailTerminalSmallPrimeShape (effective length : ℝ) : ℝ :=
  exp (-0.1 * (effective * length - 17)) + exp (-(effective * length - 17)) +
    (1.25506 / (0.9 * (effective * length - 17)) + 1.058 / (2 * (3 / 32) * length)) *
      sprintTailCoshRemainder (2.264 + log (length / 280)) +
    exp ((3 * (3 / 32) - effective) * length + 17) +
    (1 / 2) * 1.058 * exp (17 - ((effective - 21 / 80) / 3) * length) *
      (1 / ((21 / 80) * length) + 2 / ((3 / 32) * length))

theorem tailSmallPrimeAnchor_remainder :
    (1.298 : ℝ) ≤ sprintTailCoshRemainder 2.264 ∧
    sprintTailCoshRemainder 2.264 ≤ 1.301 ∧
    0 ≤ (sinh 2.264 - 2.264) / sprintTailCoshRemainder 2.264 ∧
    (sinh 2.264 - 2.264) / sprintTailCoshRemainder 2.264 ≤ 2 := by
  have approx := ordinaryRationalExp_sound (argument := 283 / 125) (scale := 4) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have low : (9621 / 1000 : ℚ) ≤ (ordinaryRationalExp (283 / 125) 4 12).1 := by decide +kernel
  have high : (ordinaryRationalExp (283 / 125) 4 12).2 ≤ (4811 / 500 : ℚ) := by decide +kernel
  have expLower := ((Rat.cast_le (K := ℝ)).mpr low).trans approx.1
  have expUpper := approx.2.trans ((Rat.cast_le (K := ℝ)).mpr high)
  norm_num at expLower expUpper
  rw [show (283 / 125 : ℝ) = 2.264 by norm_num] at expLower expUpper
  have invLower := one_div_le_one_div_of_le (exp_pos (2.264 : ℝ)) expUpper
  have invUpper := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9621 / 1000) expLower
  have lower : (1.298 : ℝ) ≤ sprintTailCoshRemainder 2.264 := by
    unfold sprintTailCoshRemainder
    rw [cosh_eq, exp_neg, ← one_div]
    linarith only [expLower, invLower]
  have upper : sprintTailCoshRemainder 2.264 ≤ 1.301 := by
    unfold sprintTailCoshRemainder
    rw [cosh_eq, exp_neg, ← one_div]
    linarith only [expUpper, invUpper]
  have positive : 0 < sprintTailCoshRemainder 2.264 := by linarith only [lower]
  refine ⟨lower, upper, div_nonneg ?_ positive.le, (div_le_iff₀ positive).mpr ?_⟩
  · rw [sinh_eq, exp_neg, ← one_div]
    linarith only [expLower, invUpper]
  · rw [sinh_eq, exp_neg, ← one_div]
    linarith only [expUpper, invLower, lower]

set_option maxHeartbeats 900000 in
theorem sprintTailTerminal_smallPrime_shape_decay {effective length rate : ℝ}
    (tail : 280 ≤ length) (effectiveLower : 0.4756659 ≤ effective) (rateLower : 0.0228 ≤ rate) :
    (length^3 * exp (-rate * length)) * sprintTailTerminalSmallPrimeShape effective length ≤
      ((280 : ℝ)^3 * exp (-rate * 280)) * sprintTailTerminalSmallPrimeShape effective 280 := by
  let angular (L : ℝ) := 1.25506 / (0.9 * (effective * L - 17)) + 1.058 / (2 * (3 / 32) * L)
  have lengthPositive : 0 < length := by linarith only [tail]
  have effectivePositive : 0 < effective := by linarith only [effectiveLower]
  have slope : 1 / (280 : ℝ) + 2 / (280 - 0) ≤ rate :=
    (by norm_num : 1 / (280 : ℝ) + 2 / (280 - 0) ≤ 0.0228).trans rateLower
  have cubic : length^3 * exp (-rate * length) ≤ (280 : ℝ)^3 * exp (-rate * 280) := by
    convert tail_shifted_square_cubic_decay_at_left (shift := 0) (rate := rate)
      (by norm_num) tail (by norm_num) slope using 1 <;> ring
  have polynomialNonnegative : 0 ≤ (280 : ℝ)^3 * exp (-rate * 280) := by positivity
  have effectiveMonotone := mul_le_mul_of_nonneg_left tail effectivePositive.le
  have first := mul_le_mul cubic
    (exp_le_exp.mpr (show -0.1 * (effective * length - 17) ≤ -0.1 * (effective * 280 - 17) by
      linarith only [effectiveMonotone])) (exp_pos _).le polynomialNonnegative
  have second := mul_le_mul cubic
    (exp_le_exp.mpr (show -(effective * length - 17) ≤ -(effective * 280 - 17) by
      linarith only [effectiveMonotone])) (exp_pos _).le polynomialNonnegative
  have fourthSlope : 3 * (3 / 32) - effective ≤ 0 := by linarith only [effectiveLower]
  have fourth := mul_le_mul cubic
    (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonpos_left tail fourthSlope) 17))
      (exp_pos _).le polynomialNonnegative
  have fifthSlope : (effective - 21 / 80) / 3 ≥ 0 := by linarith only [effectiveLower]
  have fifthExp := exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left tail fifthSlope) 17)
  have fifthFirst := one_div_le_one_div_of_le (show (0 : ℝ) < (21 / 80) * 280 by norm_num)
    (mul_le_mul_of_nonneg_left tail (show (0 : ℝ) ≤ 21 / 80 by norm_num))
  have fifthSecond := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
    (show (0 : ℝ) < (3 / 32) * 280 by norm_num)
      (mul_le_mul_of_nonneg_left tail (show (0 : ℝ) ≤ 3 / 32 by norm_num))
  have fifth := mul_le_mul cubic
    (mul_le_mul (mul_le_mul_of_nonneg_left fifthExp (show (0 : ℝ) ≤ (1 / 2) * 1.058 by norm_num))
      (add_le_add fifthFirst fifthSecond) (by positivity) (by positivity))
    (by positivity) polynomialNonnegative
  have angularAnchorPositive : 0 < angular 280 := by
    have physical : 0 < effective * 280 - 17 := by linarith only [effectiveLower]
    unfold angular
    positivity
  have angularBound : angular length ≤ (280 / length) * angular 280 := by
    have denominator : 0 < (0.9 * effective) * 280 - (0.9 * 17) := by
      linarith only [effectiveLower]
    have reciprocal := tail_shifted_reciprocal_upper (slope := 0.9 * effective) (shift := 0.9 * 17)
      (by norm_num) tail (by norm_num) denominator
    have transported := mul_le_mul_of_nonneg_left reciprocal (show (0 : ℝ) ≤ 1.25506 by norm_num)
    have leftEquiv (L : ℝ) : (0.9 * effective) * L - 0.9 * 17 = 0.9 * (effective * L - 17) := by ring
    rw [leftEquiv, leftEquiv] at transported
    have markEq : (1.058 : ℝ) / (2 * (3 / 32) * length) =
        (280 / length) * (1.058 / (2 * (3 / 32) * 280)) := by
      field_simp [lengthPositive.ne']
    unfold angular
    rw [markEq, mul_add]
    simpa only [div_eq_mul_inv, one_mul, add_comm, mul_comm, mul_left_comm, mul_assoc] using
      add_le_add_right transported ((280 / length) * (1.058 / (2 * (3 / 32) * 280)))
  have remainderPositive : 0 ≤ sprintTailCoshRemainder (2.264 + log (length / 280)) :=
    (sprintTailCoshRemainder_pos (add_pos_of_pos_of_nonneg (by norm_num)
      (log_nonneg ((le_div_iff₀ (by norm_num : (0 : ℝ) < 280)).mpr (by simpa using tail))))).le
  have elasticity := tailSmallPrimeAnchor_remainder.2.2
  have kernel := tail_five_kernel_decay_after_anchor (anchor := 280) (length := length) (rate := rate)
    (position := 2.264) (by norm_num) tail (by norm_num)
    (by linarith only [elasticity.1]) (by linarith only [elasticity.2, rateLower])
  have middle : (length^3 * exp (-rate * length)) *
      (angular length * sprintTailCoshRemainder (2.264 + log (length / 280))) ≤
      ((280 : ℝ)^3 * exp (-rate * 280)) * (angular 280 * sprintTailCoshRemainder 2.264) := by
    calc
      _ ≤ (length^3 * exp (-rate * length)) *
          (((280 / length) * angular 280) * sprintTailCoshRemainder (2.264 + log (length / 280))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right angularBound remainderPositive) (by positivity)
      _ = (280 * angular 280) *
          ((length^2 * sprintTailCoshRemainder (2.264 + log (length / 280))) * exp (-rate * length)) := by
        field_simp [lengthPositive.ne']
      _ ≤ (280 * angular 280) *
          (((280 : ℝ)^2 * sprintTailCoshRemainder 2.264) * exp (-rate * 280)) :=
        mul_le_mul_of_nonneg_left kernel (by positivity)
      _ = _ := by ring
  change _ * (_ + _ + angular length * _ + _ + _) ≤ _ * (_ + _ + angular 280 * _ + _ + _)
  rw [show (280 / 280 : ℝ) = 1 by norm_num, log_one, add_zero]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add first second) middle)
    (by simpa only [add_comm (17 : ℝ)] using fourth)) (by simpa only [mul_add] using fifth)

#print axioms sprintTailTerminal_smallPrime_shape_decay

end

end UnifiedSievePilot
