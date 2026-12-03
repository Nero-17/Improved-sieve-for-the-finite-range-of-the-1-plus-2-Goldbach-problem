import ChenSections.SectionFour.Directed
import ChenSections.MiddleRevisedPrincipalBudget

open Real ChenSections.LowerRowProof ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

noncomputable section

def upperSwitchEulerCorrection (length : ℝ) : ℝ :=
  exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) /
    (1 - 1 / (exp ((3 / 32) * length - 1 / 80) - 2)) ^ 2

def upperSwitchEulerError (length : ℝ) : ℝ :=
  max (2 * exp (-((3 / 32) * length) / 2) / ((3 / 32) * length)) 0.000222

/-- The normalized multiplier at the end of the principal switched calculation. -/
def upperSwitchPrincipalNormalizer (length : ℝ) : ℝ :=
  (1.78108 * (3 / 32) * length * upperSwitchEulerCorrection length) /
    ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem upperSwitchEuler_exact_numbers :
    (4616.99804 : ℝ) ≤ exp (135 / 16) ∧
    (4559.64477 : ℝ) ≤ exp (135 / 16 - 1 / 80) ∧
    exp (1 / ((3 / 32) * (4616.99804 - 2))) ≤ 1.002314 ∧
    2 * exp (-(135 / 16) / 2) / (135 / 16) ≤ 0.003488482 := by
  let first := expRational (135 / 16)
  let second := expRational (135 / 16 - 1 / 80)
  let numerator := expRational (1 / ((3 / 32) * (4616.99804 - 2)))
  let error := expTimes (2 / (135 / 16)) (-(135 / 16) / 2)
  have firstBound := ((Rat.cast_le (K := ℝ)).mpr (show (4616.99804 : ℚ) ≤ first.lo by decide +kernel)).trans
    (first.sound (by decide +kernel)).1
  have secondBound := ((Rat.cast_le (K := ℝ)).mpr (show (4559.64477 : ℚ) ≤ second.lo by decide +kernel)).trans
    (second.sound (by decide +kernel)).1
  have numeratorBound := (numerator.sound (by decide +kernel)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show numerator.hi ≤ (1.002314 : ℚ) by decide +kernel))
  have errorBound := (error.sound (by decide +kernel)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show error.hi ≤ (0.003488482 : ℚ) by decide +kernel))
  norm_num at firstBound secondBound numeratorBound errorBound ⊢
  exact ⟨firstBound, secondBound, numeratorBound, by linarith only [errorBound]⟩

theorem upperSwitchEulerCorrection_bounds {length : ℝ} (lengthLower : 90 ≤ length) :
    0 ≤ upperSwitchEulerCorrection length ∧ upperSwitchEulerCorrection length ≤ 1.002754 := by
  have exponentLower : (135 / 16 : ℝ) ≤ (3 / 32) * length := by linarith
  have first := upperSwitchEuler_exact_numbers.1.trans (exp_le_exp.mpr exponentLower)
  have second := upperSwitchEuler_exact_numbers.2.1.trans
    (exp_le_exp.mpr (sub_le_sub_right exponentLower (1 / 80)))
  have numeratorOrder : exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) ≤ 1.002314 := by
    apply le_trans _ upperSwitchEuler_exact_numbers.2.2.1
    apply exp_le_exp.mpr
    simp only [one_div]
    apply inv_anti₀ (by norm_num)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right first _) (by norm_num)
  have denominatorOrder : 1 - 1 / (4559.64477 - 2 : ℝ) ≤
      1 - 1 / (exp ((3 / 32) * length - 1 / 80) - 2) := by
    apply sub_le_sub_left
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4559.64477 - 2)
      (sub_le_sub_right second 2)
  have denominatorPositive : 0 < 1 - 1 / (4559.64477 - 2 : ℝ) := by norm_num
  unfold upperSwitchEulerCorrection
  refine ⟨div_nonneg (exp_pos _).le (sq_nonneg _), ?_⟩
  calc
    _ ≤ (1.002314 : ℝ) / (1 - 1 / (4559.64477 - 2)) ^ 2 :=
      div_le_div₀ (by norm_num) numeratorOrder (by positivity)
        (pow_le_pow_left₀ denominatorPositive.le denominatorOrder 2)
    _ ≤ _ := by norm_num

theorem upperSwitchEulerError_le {length : ℝ} (lengthLower : 90 ≤ length) :
    upperSwitchEulerError length ≤ 0.003488482 := by
  have exponentLower : (135 / 16 : ℝ) ≤ (3 / 32) * length := by linarith
  unfold upperSwitchEulerError
  refine max_le ?_ (by norm_num)
  refine (div_le_div₀ (by positivity) ?_ (by norm_num) exponentLower).trans
    upperSwitchEuler_exact_numbers.2.2.2
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

/-- The exact handoff multiplier is nonnegative and at most 0.759518. -/
theorem upperSwitchPrincipalNormalizer_bounds {length : ℝ} (lengthLower : 90 ≤ length) :
    0 ≤ upperSwitchPrincipalNormalizer length ∧ upperSwitchPrincipalNormalizer length ≤ 0.759518 := by
  have lengthNonnegative : 0 ≤ length := by linarith
  have selbergPositive : 0 < (19 / 80) * length - 1.465 := by linarith
  have complementPositive : 0 < 1 - upperSwitchEulerError length := by
    linarith [upperSwitchEulerError_le lengthLower]
  have correction := upperSwitchEulerCorrection_bounds lengthLower
  have lengthRatio :
      length / ((19 / 80) * length - 1.465) ≤ (90 : ℝ) / ((19 / 80) * 90 - 1.465) := by
    apply (div_le_div_iff₀ selbergPositive (by norm_num)).mpr
    linarith only [lengthLower]
  have errorRatio :
      1 / (1 - upperSwitchEulerError length) ≤ 1 / (1 - 0.003488482 : ℝ) := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 0.003488482)
      (sub_le_sub_left (upperSwitchEulerError_le lengthLower) 1)
  unfold upperSwitchPrincipalNormalizer
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) lengthNonnegative) correction.1)
    (mul_nonneg complementPositive.le selbergPositive.le), ?_⟩
  calc
    _ = (1.78108 * (3 / 32)) * upperSwitchEulerCorrection length *
        (length / ((19 / 80) * length - 1.465)) * (1 / (1 - upperSwitchEulerError length)) := by
      field_simp [complementPositive.ne', selbergPositive.ne'] <;> ring
    _ ≤ (1.78108 * (3 / 32) : ℝ) * 1.002754 * (90 / ((19 / 80) * 90 - 1.465)) *
        (1 / (1 - 0.003488482)) := by
      apply mul_le_mul _ errorRatio (by positivity) (by norm_num)
      apply mul_le_mul _ lengthRatio (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_left correction.2 (by norm_num)
    _ ≤ _ := by norm_num

#print axioms upperSwitchEulerCorrection_bounds
#print axioms upperSwitchEulerError_le
#print axioms upperSwitchPrincipalNormalizer_bounds

end

end ChenSections.MiddleRevised
