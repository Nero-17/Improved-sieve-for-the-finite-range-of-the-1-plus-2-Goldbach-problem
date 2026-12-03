import ChenSections.MiddleRevisedRadialDerivative

namespace ChenSections.SectionFour

open MeasureTheory Real Set ChenSections.MiddleRevised

noncomputable section

def upperShortAlpha : ℝ := 337 / 3600

def upperShortLongGate : ℝ := 31 / 96

def upperShortV : ℝ := log ((1 - upperShortAlpha - upperShortLongGate) / upperShortLongGate)

def upperShortStart (length : ℝ) : ℝ := upperShortAlpha * length

def upperShortFinish (length radius longGate : ℝ) : ℝ := length * (radius - 2 * longGate)

def upperShortDiagonalWeight (length radius longGate u : ℝ) : ℝ :=
  longGateDensity (radius - u / length) longGate longGate / 4

private theorem upperShortLongGate_positive : 0 < upperShortLongGate := by norm_num [upperShortLongGate]

theorem upperShortDiagonalWeight_nonneg {length radius longGate u : ℝ} (longPositive : 0 < longGate) :
    0 ≤ upperShortDiagonalWeight length radius longGate u := by
  rw [upperShortDiagonalWeight, longGateDensity_eq_reciprocal_integral longPositive longPositive]
  apply div_nonneg _ (by norm_num)
  apply setIntegral_nonneg measurableSet_Ioc
  intro t inside
  exact div_nonneg (by norm_num) (mul_nonneg (longPositive.le.trans inside.1.le)
    (by linarith [inside.2]))

theorem upperShortDiagonalWeight_at_start_le {length radius longGate : ℝ}
    (lengthPositive : 0 < length) (longLower : upperShortLongGate ≤ longGate)
    (longUpper : longGate ≤ 65 / 192) (radiusLe : radius ≤ 1) :
    upperShortDiagonalWeight length radius longGate (upperShortStart length) ≤
      upperShortV / (2 * (1 - upperShortAlpha)) := by
  have minimumPositive := upperShortLongGate_positive
  have longPositive := minimumPositive.trans_le longLower
  have startRatio : upperShortStart length / length = upperShortAlpha := by
    unfold upperShortStart
    exact mul_div_cancel_right₀ _ lengthPositive.ne'
  have oneSubPositive : 0 < 1 - upperShortAlpha := by norm_num [upperShortAlpha]
  have longSupport : longGate + longGate < 1 - upperShortAlpha := by
    norm_num [upperShortAlpha] at longUpper ⊢
    linarith only [longUpper]
  have argumentUpper : (1 - upperShortAlpha - 2 * longGate) / longGate ≤ 1 := by
    apply (div_le_iff₀ longPositive).2
    norm_num [upperShortAlpha, upperShortLongGate] at longLower ⊢
    linarith only [longLower]
  have argumentOrder : (radius - upperShortAlpha - 2 * longGate) / longGate ≤
      (1 - upperShortAlpha - 2 * longGate) / longGate :=
    div_le_div_of_nonneg_right (by linarith only [radiusLe]) longPositive.le
  have increasing := radialKernel_monotoneOn (argumentOrder.trans argumentUpper) argumentUpper argumentOrder
  have ratioPositive : 0 < (1 - upperShortAlpha - longGate) / longGate :=
    div_pos (by linarith only [longSupport, longPositive]) longPositive
  have ratioOrder : (1 - upperShortAlpha - longGate) / longGate ≤
      (1 - upperShortAlpha - upperShortLongGate) / upperShortLongGate := by
    apply (div_le_div_iff₀ longPositive minimumPositive).2
    nlinarith only [mul_le_mul_of_nonneg_left longLower oneSubPositive.le]
  have logOrder : log ((1 - upperShortAlpha - longGate) / longGate) ≤ upperShortV :=
    Real.log_le_log ratioPositive ratioOrder
  calc
    _ ≤ longGateDensity (1 - upperShortAlpha) longGate longGate / 4 := by
      simp only [upperShortDiagonalWeight, startRatio, longGateDensity_diagonal_eq_radialKernel longPositive]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right increasing longPositive.le) (by norm_num)
    _ ≤ (upperShortV + upperShortV) / (1 - upperShortAlpha) / 4 := by
      rw [longGateDensity, ite_eq_left longSupport, ← div_mul_div_comm, Real.log_mul ratioPositive.ne' ratioPositive.ne']
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add logOrder logOrder)
        oneSubPositive.le) (by norm_num)
    _ = _ := by
      field_simp [oneSubPositive.ne']
      ring


end

end ChenSections.SectionFour
