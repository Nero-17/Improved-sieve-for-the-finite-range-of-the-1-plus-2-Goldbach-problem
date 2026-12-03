import SprintTailQuadratureFinalBounds
import ChenSections.EulerGamma

namespace UnifiedSievePilot

open Chen.LinearSieve MeasureTheory Real Set

noncomputable section

/-- The marked classical upper-sieve value at logarithmic mark coordinate. -/
def tailClassicalMarkNumerator (mark : ℝ) : ℝ :=
  upperLinearSieveFunction ((19 / 40 - mark) / (3 / 32))

/-- The limiting marked prime density, including the factor one half. -/
def tailClassicalLowMarkDensity (mark : ℝ) : ℝ :=
  tailClassicalMarkNumerator mark / (2 * mark)

theorem tailClassicalMarkNumerator_monotone : MonotoneOn tailClassicalMarkNumerator (Icc (3 / 32) (21 / 80)) := by
  intro left hleft right hright ordered
  unfold tailClassicalMarkNumerator upperLinearSieveFunction
  apply add_le_add_right
  exact antitoneOn_upperContinuousError (by
    change (1 : ℝ) < (19 / 40 - right) / (3 / 32)
    linarith only [hright.2]) (by
    change (1 : ℝ) < (19 / 40 - left) / (3 / 32)
    linarith only [hleft.2]) (by linarith only [ordered])

theorem tailClassicalMarkNumerator_upper {mark : ℝ} (member : mark ∈ Icc (3 / 32) (21 / 80)) :
    tailClassicalMarkNumerator mark ≤ 1.572 := by
  have endpoint := tailClassicalMarkNumerator_monotone member
    (show (21 / 80 : ℝ) ∈ Icc (3 / 32) (21 / 80) by constructor <;> norm_num) member.2
  apply endpoint.trans
  unfold tailClassicalMarkNumerator
  rw [show ((19 : ℝ) / 40 - 21 / 80) / (3 / 32) = 34 / 15 by norm_num,
    upperLinearSieveFunction_initial_calibrated (34 / 15) (by norm_num) (by norm_num)]
  linarith only [ChenSections.EulerGamma.exp_gamma_bounds.2]

theorem tailClassicalMarkNumerator_endpoint {mark : ℝ} (member : mark ∈ Icc (3 / 32) (21 / 80)) :
    tailClassicalMarkNumerator mark / 2 ≤ 1.78108 * (3 / 32) / (0.475 - 21 / 80) := by
  have endpoint := tailClassicalMarkNumerator_monotone member
    (show (21 / 80 : ℝ) ∈ Icc (3 / 32) (21 / 80) by constructor <;> norm_num) member.2
  unfold tailClassicalMarkNumerator at endpoint
  rw [show ((19 : ℝ) / 40 - 21 / 80) / (3 / 32) = 34 / 15 by norm_num,
    upperLinearSieveFunction_initial_calibrated (34 / 15) (by norm_num) (by norm_num)] at endpoint
  unfold tailClassicalMarkNumerator
  linarith only [endpoint, ChenSections.EulerGamma.exp_gamma_bounds.2]

theorem tailClassicalMarkNumerator_nonnegative {mark : ℝ} (member : mark ∈ Icc (3 / 32) (21 / 80)) :
    0 ≤ tailClassicalMarkNumerator mark := by
  unfold tailClassicalMarkNumerator
  exact zero_le_one.trans (upperLinearSieveFunction_ge_one _ (by linarith only [member.2]))

theorem tailClassicalLowMarkDensity_continuous :
    ContinuousOn tailClassicalLowMarkDensity (Icc (3 / 32) (21 / 80)) := by
  unfold tailClassicalLowMarkDensity tailClassicalMarkNumerator
  refine (continuousOn_upperLinearSieveFunction.comp
    ((continuousOn_const.sub continuousOn_id).div_const (3 / 32)) ?_).div
    (continuousOn_const.mul continuousOn_id) ?_
  · intro mark member
    change (1 : ℝ) < (19 / 40 - mark) / (3 / 32)
    linarith only [member.2]
  · intro mark member
    change (2 : ℝ) * mark ≠ 0
    linarith only [member.1]

set_option maxHeartbeats 1000000 in
private theorem tailClassicalLowMark_early :
    (∫ mark in (3 / 32 : ℝ)..(31 / 160), tailClassicalLowMarkDensity mark) =
      exp eulerMascheroniConstant * tailSieveMarkedIntegral := by
  have substitution := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 16 / 15)
    (c := 3 / 32) tailClassicalLowMarkDensity (by norm_num) (3 / 32)
  norm_num only [mul_zero, zero_add, smul_eq_mul,
    show (3 / 32 : ℝ) * (16 / 15) + (3 / 32) = 31 / 160 by norm_num] at substitution
  have changeVariable :
      (∫ mark in (3 / 32 : ℝ)..(31 / 160), tailClassicalLowMarkDensity mark) =
        (3 / 32 : ℝ) * ∫ t in (0 : ℝ)..(16 / 15), tailClassicalLowMarkDensity (3 / 32 * t + 3 / 32) := by
    rw [substitution]
    ring
  rw [changeVariable]
  unfold tailSieveMarkedIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t member
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 16 / 15)] at member
  dsimp only
  unfold tailClassicalLowMarkDensity tailClassicalMarkNumerator
  rw [show ((19 : ℝ) / 40 - (3 / 32 * t + 3 / 32)) / (3 / 32) = 3 + (16 / 15 - t) by ring,
    tailSieve_upper_three_to_five (sub_nonneg.mpr member.2) (by linarith only [member.1]),
    linearSieveInitialConstant_eq_two_exp_eulerMascheroni]
  have first : (1 : ℝ) + t ≠ 0 := by linarith only [member.1]
  have second : (61 / 15 : ℝ) - t ≠ 0 := by linarith only [member.2]
  rw [show (3 : ℝ) + (16 / 15 - t) = 61 / 15 - t by ring,
    show (2 : ℝ) * (3 / 32 * t + 3 / 32) = (3 / 16) * (1 + t) by ring]
  field_simp [first, second]
  <;> ring

set_option maxHeartbeats 1000000 in
private theorem tailClassicalLowMark_late :
    (∫ mark in (31 / 160 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark) =
      exp eulerMascheroniConstant * ((15 / 76) * log (945 / 527)) := by
  let primitive (mark : ℝ) := exp eulerMascheroniConstant * (15 / 76) * (log mark - log (19 / 40 - mark))
  have integral : IntervalIntegrable tailClassicalLowMarkDensity volume (31 / 160) (21 / 80) :=
    (tailClassicalLowMarkDensity_continuous.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have derivative (mark : ℝ) (member : mark ∈ uIcc (31 / 160) (21 / 80)) :
      HasDerivAt primitive (tailClassicalLowMarkDensity mark) mark := by
    rw [uIcc_of_le (by norm_num : (31 / 160 : ℝ) ≤ 21 / 80)] at member
    have positive : 0 < mark := by linarith only [member.1]
    have below : (0 : ℝ) < 19 / 40 - mark := by linarith only [member.2]
    have capacityLower : (1 : ℝ) < (19 / 40 - mark) / (3 / 32) := by linarith only [member.2]
    have capacityUpper : (19 / 40 - mark) / (3 / 32) ≤ (3 : ℝ) := by linarith only [member.1]
    have logOne : HasDerivAt log (1 / mark) mark := by
      simpa only [one_div] using hasDerivAt_log positive.ne'
    have affine := (hasDerivAt_const mark (19 / 40 : ℝ)).sub (hasDerivAt_id mark)
    have logTwo : HasDerivAt (fun x : ℝ => log (19 / 40 - x)) (-1 / (19 / 40 - mark)) mark := by
      simpa only [Pi.sub_apply, id_eq, zero_sub] using affine.log below.ne'
    have primitiveDeriv : HasDerivAt primitive
        (exp eulerMascheroniConstant * (15 / 76) * (1 / mark - (-1 / (19 / 40 - mark)))) mark :=
      (logOne.sub logTwo).const_mul _
    have derivativeValue : tailClassicalLowMarkDensity mark =
        exp eulerMascheroniConstant * (15 / 76) * (1 / mark - (-1 / (19 / 40 - mark))) := by
      unfold tailClassicalLowMarkDensity tailClassicalMarkNumerator
      rw [upperLinearSieveFunction_initial_calibrated _ capacityLower capacityUpper]
      have numeratorNonzero : (19 : ℝ) - 40 * mark ≠ 0 := by linarith only [below]
      field_simp [positive.ne', below.ne', numeratorNonzero]
      <;> ring
    rw [derivativeValue]
    exact primitiveDeriv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative integral]
  have rightLog : log (21 / 80 : ℝ) - log (19 / 40 - 21 / 80 : ℝ) = log (21 / 17 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have leftLog : log (31 / 160 : ℝ) - log (19 / 40 - 31 / 160 : ℝ) = log (31 / 45 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have logarithm : log (945 / 527 : ℝ) = log (21 / 17 : ℝ) - log (31 / 45 : ℝ) := by
    calc
      _ = log ((21 / 17 : ℝ) / (31 / 45)) := by congr 1; norm_num
      _ = _ := log_div (by norm_num) (by norm_num)
  unfold primitive
  rw [rightLog, leftLog, logarithm]
  ring

/-- The calibrated continuous low-mark baseline at the manuscript constants. -/
def tailClassicalLowMarkNet : ℝ :=
  lowerLinearSieveFunction (76 / 15) -
    ∫ mark in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark

theorem tailClassicalLowMarkNet_eq :
    tailClassicalLowMarkNet =
      exp eulerMascheroniConstant *
        (2 * (log (61 / 15) + tailSieveCubicIntegral (16 / 15)) / (76 / 15) -
          tailSieveMarkedIntegral - (15 / 76) * log (945 / 527)) := by
  have leftIntegrable : IntervalIntegrable tailClassicalLowMarkDensity volume (3 / 32) (31 / 160) :=
    (tailClassicalLowMarkDensity_continuous.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have rightIntegrable : IntervalIntegrable tailClassicalLowMarkDensity volume (31 / 160) (21 / 80) :=
    (tailClassicalLowMarkDensity_continuous.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have root := tailSieve_lower_four_to_six (width := 16 / 15) (by norm_num) (by norm_num)
  rw [show (4 : ℝ) + 16 / 15 = 76 / 15 by norm_num,
    show (3 : ℝ) + 16 / 15 = 61 / 15 by norm_num, linearSieveInitialConstant_eq_two_exp_eulerMascheroni] at root
  unfold tailClassicalLowMarkNet
  rw [← intervalIntegral.integral_add_adjacent_intervals leftIntegrable rightIntegrable,
    tailClassicalLowMark_early, tailClassicalLowMark_late, root]
  ring

#print axioms tailClassicalLowMarkNet_eq

end

end UnifiedSievePilot
