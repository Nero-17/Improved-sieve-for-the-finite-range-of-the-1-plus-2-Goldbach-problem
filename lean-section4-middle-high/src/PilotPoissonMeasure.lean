import PilotPoissonMoments
import ChenSections.MiddleRevisedPoissonKernelRepresentation

namespace UnifiedSievePilot

open ChenSections.MiddleRevised MeasureTheory Real

noncomputable section

theorem pilotPoissonFourthDensity_measurable : Measurable pilotPoissonFourthDensity := by
  unfold pilotPoissonFourthDensity pilotPoissonDenominator
  fun_prop

theorem pilotPoissonFourthDensity_nonneg (y : ℝ) : 0 ≤ pilotPoissonFourthDensity y := by
  unfold pilotPoissonFourthDensity pilotPoissonDenominator
  positivity

private theorem denominator_eq_normalized {width : ℝ} (positive : 0 < width) (y : ℝ) :
    pilotPoissonDenominator width y = normalizedPoissonDensity width y / (2 * width) := by
  unfold pilotPoissonDenominator normalizedPoissonDensity
  field_simp [positive.ne', Real.pi_ne_zero, show y ^ 2 + width ^ 2 ≠ 0 by positivity]

private theorem denominator_integrable {width : ℝ} (positive : 0 < width) :
    Integrable (pilotPoissonDenominator width) := by
  change Integrable (fun y => pilotPoissonDenominator width y)
  simp_rw [denominator_eq_normalized positive]
  exact (normalizedPoissonDensity_integrable positive).div_const _

/-- The full two-width weight is integrable with its exact common mass. -/
theorem pilotPoissonFourthDensity_integral :
    (∫ y : ℝ, pilotPoissonFourthDensity y) = (1 + 4 / sqrt 3) / 13 := by
  have rootPos : 0 < sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have secondPos : (0 : ℝ) < 5 / 2 := by norm_num
  have first := (denominator_integrable rootPos).const_mul (8 / 13)
  have second := (denominator_integrable secondPos).const_mul (5 / 13)
  unfold pilotPoissonFourthDensity
  rw [integral_add first second, integral_const_mul, integral_const_mul]
  simp_rw [denominator_eq_normalized rootPos, denominator_eq_normalized secondPos, integral_div,
    normalizedPoissonDensity_integral rootPos, normalizedPoissonDensity_integral secondPos]
  field_simp [rootPos.ne']
  ring

theorem pilotPoissonFourthDensity_integrable : Integrable pilotPoissonFourthDensity := by
  apply Integrable.of_integral_ne_zero
  rw [pilotPoissonFourthDensity_integral]
  positivity

/-- The absolute Mellin denominator for the swapped long-prime pair is
bounded by the two-width density used in the fourth moment. -/
theorem pilotPoissonMellinBaseDensity_le (y : ℝ) :
    1 / (2 * π * sqrt ((y ^ 2 + 9 / 4) * (y ^ 2 + 25 / 4))) ≤ pilotPoissonFourthDensity y := by
  have comparison := mul_le_mul_of_nonneg_left (r009_mellin_base_denominator_le y)
    (show 0 ≤ 1 / (2 * π) by positivity)
  unfold pilotPoissonFourthDensity pilotPoissonDenominator
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), show (5 / 2 : ℝ) ^ 2 = 25 / 4 by norm_num]
  convert comparison using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

#print axioms pilotPoissonFourthDensity_integral
#print axioms pilotPoissonMellinBaseDensity_le

end

end UnifiedSievePilot
