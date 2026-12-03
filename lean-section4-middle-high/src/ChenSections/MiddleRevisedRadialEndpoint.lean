import ChenSections.MiddleRevisedRadialAtOne
import ChenSections.MiddleRevisedRadialSeriesNumerics
import ChenSections.MiddleRevisedRadialWeightedGlue

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

private theorem radialB_at_one_le_series {shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate)
    (supported : shortGate + 2 * longGate < 1) :
    radialB 1 shortGate longGate ≤ radialSeriesUpper (1 - 2 * longGate)
      ((1 - 2 * longGate - shortGate) / (1 - shortGate)) := by
  let remainder := 1 - 2 * longGate
  let cutoff := (1 - 2 * longGate - shortGate) / (1 - shortGate)
  have shortLt : shortGate < 1 := by linarith
  have cutoffNonneg : 0 ≤ cutoff := by
    exact div_nonneg (by linarith) (sub_nonneg.mpr shortLt.le)
  have cutoffLt : cutoff < remainder := by
    apply (div_lt_iff₀ (sub_pos.mpr shortLt)).mpr
    nlinarith only [mul_pos shortPos longPos]
  have remainderLtOne : remainder < 1 := by
    change 1 - 2 * longGate < 1
    linarith
  have cutoffBelowOne : cutoff < 1 := cutoffLt.trans remainderLtOne
  let first (x : ℝ) := x / (remainder - x)
  let third (x : ℝ) := x^3 / (remainder - x) / 3
  let fifth (x : ℝ) := x^5 / (remainder - x) / (5 * (1 - cutoff^2))
  have firstContinuous : ContinuousOn first (Icc 0 cutoff) := by
    intro x hx
    have remaining : 0 < remainder - x := by linarith [hx.2]
    exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id) remaining.ne').continuousWithinAt
  have thirdContinuous : ContinuousOn third (Icc 0 cutoff) := by
    intro x hx
    have remaining : 0 < remainder - x := by linarith [hx.2]
    exact (((continuousAt_id.pow 3).div (continuousAt_const.sub continuousAt_id) remaining.ne').div_const 3).continuousWithinAt
  have fifthContinuous : ContinuousOn fifth (Icc 0 cutoff) := by
    intro x hx
    have remaining : 0 < remainder - x := by linarith [hx.2]
    exact (((continuousAt_id.pow 5).div (continuousAt_const.sub continuousAt_id) remaining.ne').div_const _).continuousWithinAt
  have firstIntegral : IntervalIntegrable first volume 0 cutoff :=
    firstContinuous.intervalIntegrable_of_Icc cutoffNonneg
  have thirdIntegral : IntervalIntegrable third volume 0 cutoff :=
    thirdContinuous.intervalIntegrable_of_Icc cutoffNonneg
  have fifthIntegral : IntervalIntegrable fifth volume 0 cutoff :=
    fifthContinuous.intervalIntegrable_of_Icc cutoffNonneg
  let kernel (x : ℝ) := log ((1 + x) / (1 - x)) / (2 * (remainder - x))
  have kernelContinuous : ContinuousOn kernel (Icc 0 cutoff) := by
    intro x hx
    have left : 0 < 1 + x := by linarith [hx.1]
    have right : 0 < 1 - x := by linarith [hx.2]
    have remaining : 0 < 2 * (remainder - x) := by linarith [hx.2]
    have ratio : 0 < (1 + x) / (1 - x) := div_pos left right
    exact ((((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) right.ne').log ratio.ne').div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) remaining.ne').continuousWithinAt
  have pointwise (x : ℝ) (hx : x ∈ Icc 0 cutoff) : kernel x ≤ first x + third x + fifth x := by
    have remaining : 0 < remainder - x := by linarith [hx.2]
    have bound := div_le_div_of_nonneg_right
      (halfLogRatio_le_cappedPolynomial hx.1 hx.2 cutoffBelowOne) remaining.le
    unfold kernel first third fifth
    calc
      _ = (log ((1 + x) / (1 - x)) / 2) / (remainder - x) := by rw [div_div]
      _ ≤ _ := bound
      _ = _ := by ring
  rw [radialB_at_one_eq_logRatio shortPos longPos supported]
  change (∫ x in 0..cutoff, kernel x) ≤ radialSeriesUpper remainder cutoff
  calc
    _ ≤ ∫ x in 0..cutoff, first x + third x + fifth x :=
      intervalIntegral.integral_mono_on cutoffNonneg
        (kernelContinuous.intervalIntegrable_of_Icc cutoffNonneg) ((firstIntegral.add thirdIntegral).add fifthIntegral) pointwise
    _ = radialSeriesUpper remainder cutoff := by
      rw [intervalIntegral.integral_add (firstIntegral.add thirdIntegral) fifthIntegral,
        intervalIntegral.integral_add firstIntegral thirdIntegral]
      unfold first third fifth radialSeriesUpper
      rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
        radialSeriesMoment_eq_integral cutoffNonneg cutoffLt 1,
        radialSeriesMoment_eq_integral cutoffNonneg cutoffLt 3,
        radialSeriesMoment_eq_integral cutoffNonneg cutoffLt 5]
      simp only [pow_one]

/-- The three actual radial nodes satisfy the strict endpoint estimate used in the weighted bound. -/
theorem upperSwitchRadialB_one_lt : upperSwitchRadialB 1 < 0.276287 := by
  have first := radialB_at_one_le_series (shortGate := 337 / 3600) (longGate := 31 / 96)
    (by norm_num) (by norm_num) (by norm_num)
  have center := radialB_at_one_le_series (shortGate := 337 / 3600) (longGate := 127 / 384)
    (by norm_num) (by norm_num) (by norm_num)
  have last := radialB_at_one_le_series (shortGate := 337 / 3600) (longGate := 65 / 192)
    (by norm_num) (by norm_num) (by norm_num)
  have comparison : upperSwitchRadialB 1 ≤ upperSwitchRadialSeries := by
    unfold upperSwitchRadialB upperSwitchRadialSeries upperSwitchSeriesNode
    linarith only [first, center, last]
  exact comparison.trans_lt upperSwitchRadialSeries_lt

/-- The actual continuous radial contribution with all three endpoints certified. -/
theorem upperSwitchRadial_integral_bound {length : ℝ} (lengthLower : 90 ≤ length) :
    6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperSwitchRadialB (1 - v / length)) ≤
      0.276287 - 1.36325 / length :=
  upperSwitch_radialB_integral_le lengthLower upperSwitchRadialB_one_lt

#print axioms upperSwitchRadialB_one_lt
#print axioms upperSwitchRadial_integral_bound

end ChenSections.MiddleRevised
