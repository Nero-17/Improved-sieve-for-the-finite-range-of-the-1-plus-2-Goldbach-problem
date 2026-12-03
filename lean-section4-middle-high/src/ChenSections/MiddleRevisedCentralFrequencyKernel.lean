import ChenSections.SectionFourQuadraticMellin
import ChenSections.MiddleRevisedPoissonZeroKernelGlue

namespace ChenSections.MiddleRevised

open Real

noncomputable section

private theorem mellinAbs_eq_real (height : ℝ) : SharedMoments.mellinAbs height =
    1 / sqrt ((height ^ 2 + 9 / 4) * (height ^ 2 + 25 / 4)) := by
  unfold SharedMoments.mellinAbs
  rw [norm_div, norm_one, ← sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem two_denominator_bound {square : ℝ} (nonnegative : 0 ≤ square) :
    1 / sqrt ((square + 9 / 4) * (square + 25 / 4)) ≤
      (8 / 13) / (square + 3) + (5 / 13) / (square + 25 / 4) := by
  have first : 0 < square + 9 / 4 := by positivity
  have second : 0 < square + 25 / 4 := by positivity
  have third : 0 < square + 3 := by positivity
  have rootPositive : 0 < sqrt ((square + 9 / 4) * (square + 25 / 4)) := sqrt_pos.mpr (mul_pos first second)
  have denominatorBound : (square + 3) * (square + 25 / 4) ≤
      (square + 5) * sqrt ((square + 9 / 4) * (square + 25 / 4)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg first.le second.le)]
    nlinarith only [mul_nonneg nonnegative second.le]
  calc
    _ ≤ (square + 5) / ((square + 3) * (square + 25 / 4)) := by
      apply (div_le_div_iff₀ rootPositive (mul_pos third second)).mpr
      simpa using denominatorBound
    _ = _ := by
      field_simp [third.ne', second.ne']
      ring

/-- The physical quadratic Mellin multiplier is bounded by the frozen two
Poisson denominators at exponent zero. -/
theorem commonFrequency_mellinKernel_le {length : ℝ} (lengthLower : 90 ≤ length) (height : ℝ) :
    ‖SectionFour.QuadraticMellin.transform length (LowerSwitchedProofMellin.critical height)‖ / (2 * π) ≤
      r009PoissonMellinDensity 0 height := by
  have transform := SectionFour.QuadraticMellin.transform_bound
    ((by norm_num : (43 : ℝ) ≤ 90).trans lengthLower) height
  rw [mellinAbs_eq_real] at transform
  calc
    _ ≤ ((8 / 13) / (height ^ 2 + 3) + (5 / 13) / (height ^ 2 + 25 / 4)) / (2 * π) :=
      div_le_div_of_nonneg_right (transform.trans (two_denominator_bound (sq_nonneg height))) (by positivity)
    _ = _ := by
      unfold r009PoissonMellinDensity poissonMellinDensity
      simp only [zero_mul, exp_zero, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [show (5 / 2 : ℝ) ^ 2 = 25 / 4 by norm_num]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem commonFrequency_mellinKernel_mass_lt : (1 + 4 / sqrt (3 : ℝ)) / 13 < 0.25457 := by
  have root : (1.73205 : ℝ) ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have reciprocal := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) < 1.73205) root
  linarith only [reciprocal]

#print axioms commonFrequency_mellinKernel_le
#print axioms commonFrequency_mellinKernel_mass_lt

end

end ChenSections.MiddleRevised
