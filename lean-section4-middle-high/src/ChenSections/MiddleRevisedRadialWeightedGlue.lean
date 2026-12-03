import ChenSections.MiddleRevisedRadialBoundaryConcavity
import ChenSections.MiddleRevisedRadialChord
import ChenSections.MiddleRevisedRadialDerivative
import ChenSections.MiddleRevisedRadialWeightedBound

open MeasureTheory Set

namespace ChenSections.MiddleRevised

noncomputable section

/-- The radial density at the three diagonal nodes used by the upper switch. -/
def upperSwitchRadialB (total : ℝ) : ℝ :=
  radialB total (337 / 3600) (31 / 96) / 4 +
    radialB total (337 / 3600) (127 / 384) / 2 +
    radialB total (337 / 3600) (65 / 192) / 4

theorem upperSwitchRadialB_mul_hasDerivAt (total : ℝ) :
    HasDerivAt (fun x => x * upperSwitchRadialB x) (upperSwitchRadialBoundary total) total := by
  have node (gate : ℝ) (gatePos : 0 < gate) :
      HasDerivAt (fun x => x * radialB x (337 / 3600) gate)
        (radialBoundary total (337 / 3600) gate) total :=
    radial_mul_hasDerivAt_all (by norm_num) gatePos
  have left := (node (31 / 96) (by norm_num)).div_const 4
  have middle := (node (127 / 384) (by norm_num)).div_const 2
  have right := (node (65 / 192) (by norm_num)).div_const 4
  have combined : HasDerivAt (fun x =>
      x * radialB x (337 / 3600) (31 / 96) / 4 +
        x * radialB x (337 / 3600) (127 / 384) / 2 +
        x * radialB x (337 / 3600) (65 / 192) / 4) (upperSwitchRadialBoundary total) total :=
    (left.fun_add middle).fun_add right
  convert combined using 1
  funext x
  unfold upperSwitchRadialB
  ring

theorem upperSwitchRadialB_continuous : Continuous upperSwitchRadialB := by
  have node (gate : ℝ) (gatePos : 0 < gate) :
      Continuous (fun x => radialB x (337 / 3600) gate) :=
    radialB_continuous (by norm_num) gatePos
  unfold upperSwitchRadialB
  exact (((node (31 / 96) (by norm_num)).div_const 4).add
      ((node (127 / 384) (by norm_num)).div_const 2)).add
    ((node (65 / 192) (by norm_num)).div_const 4)

theorem upperSwitchRadialB_monotoneOn : MonotoneOn upperSwitchRadialB (Iic 1) := by
  intro x hx y hy ordered
  have node (gate : ℝ) (gatePos : 0 < gate) (support : 1 ≤ 337 / 3600 + 3 * gate) :
      radialB x (337 / 3600) gate ≤ radialB y (337 / 3600) gate :=
    radialB_monotoneOn (by norm_num) gatePos
      ((mem_Iic.mp hx).trans support) ((mem_Iic.mp hy).trans support) ordered
  have left := node (31 / 96) (by norm_num) (by norm_num)
  have middle := node (127 / 384) (by norm_num) (by norm_num)
  have right := node (65 / 192) (by norm_num) (by norm_num)
  unfold upperSwitchRadialB
  linarith only [left, middle, right]

private theorem upperSwitchRadialB_eq_zero_of_nonpos {x : ℝ} (nonpos : x ≤ 0) :
    upperSwitchRadialB x = 0 := by
  unfold upperSwitchRadialB
  rw [radialB_eq_zero (by linarith : x ≤ 337 / 3600 + 2 * (31 / 96)),
    radialB_eq_zero (by linarith : x ≤ 337 / 3600 + 2 * (127 / 384)),
    radialB_eq_zero (by linarith : x ≤ 337 / 3600 + 2 * (65 / 192))]
  norm_num

private theorem upperSwitchRadialB_nonneg {x : ℝ} (belowOne : x ≤ 1) : 0 ≤ upperSwitchRadialB x := by
  rw [← upperSwitchRadialB_eq_zero_of_nonpos (min_le_right x 0)]
  exact upperSwitchRadialB_monotoneOn (mem_Iic.mpr ((min_le_left _ _).trans belowOne))
    (mem_Iic.mpr belowOne) (min_le_left _ _)

theorem upperSwitch_radialWeight_integrable {L : ℝ} (lengthLower : 90 ≤ L) :
    IntegrableOn (fun v => quarticRadialDensity L v * upperSwitchRadialB (1 - v / L)) (Ioi (0 : ℝ)) := by
  have lengthNonneg : 0 ≤ L := by linarith
  have quarticLength : 25 / 12 ≤ L := by linarith
  have densityContinuous : Continuous (quarticRadialDensity L) := by
    unfold quarticRadialDensity
    fun_prop
  have shiftedContinuous : Continuous (fun v : ℝ => 1 - v / L) := by fun_prop
  have integrandContinuous : Continuous (fun v => quarticRadialDensity L v * upperSwitchRadialB (1 - v / L)) :=
    densityContinuous.mul (upperSwitchRadialB_continuous.comp shiftedContinuous)
  refine ((quarticRadialDensity_integrable quarticLength).const_mul (upperSwitchRadialB 1)).mono'
    integrandContinuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
  have belowOne : 1 - v / L ≤ 1 := sub_le_self _ (div_nonneg hv.le lengthNonneg)
  have densityNonneg := quarticRadialDensity_nonneg quarticLength hv.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg densityNonneg (upperSwitchRadialB_nonneg belowOne))]
  calc
    _ ≤ quarticRadialDensity L v * upperSwitchRadialB 1 :=
      mul_le_mul_of_nonneg_left
        (upperSwitchRadialB_monotoneOn (mem_Iic.mpr belowOne) (mem_Iic.mpr le_rfl) belowOne) densityNonneg
    _ = _ := mul_comm _ _

/-- The clipped linear chord for the actual three-node upper-switch radial density. -/
theorem upperSwitch_radialB_pointwise {L v : ℝ} (lengthPos : 0 < L) (vNonneg : 0 ≤ v)
    (baselineUpper : upperSwitchRadialB 1 < 0.276287) :
    upperSwitchRadialB (1 - v / L) ≤ upperSwitchRadialB 1 -
      (upperSwitchRadialBoundary 1 - upperSwitchRadialB 1) * min (v / L) 0.04 := by
  refine upperSwitch_radial_pointwise_le_clipped_chord (D := upperSwitchRadialBoundary)
    lengthPos vNonneg le_rfl (fun x _ => upperSwitchRadialB_mul_hasDerivAt x) ?_ ?_
    upperSwitchRadialBoundary_at_one.1 upperSwitchRadialBoundary_at_one.2
    upperSwitchRadialBoundary_at_cutoff baselineUpper
  · simpa only [show (1 : ℝ) - 0.04 = 0.96 by norm_num] using upperSwitchRadialBoundary_concaveOn
  · exact upperSwitchRadialB_monotoneOn.mono (fun _ hx =>
      mem_Iic.mpr ((mem_Iic.mp hx).trans (by norm_num)))

/-- The continuous radial contribution in the upper switch, conditional on its endpoint estimate. -/
theorem upperSwitch_radialB_integral_le {L : ℝ} (lengthLower : 90 ≤ L)
    (baselineUpper : upperSwitchRadialB 1 < 0.276287) :
    6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity L v * upperSwitchRadialB (1 - v / L)) ≤
      0.276287 - 1.36325 / L := by
  have decayLower : 1.403303 ≤ upperSwitchRadialBoundary 1 - upperSwitchRadialB 1 := by
    linarith only [upperSwitchRadialBoundary_at_one.1, baselineUpper]
  exact upperSwitch_radial_integral_le lengthLower baselineUpper.le decayLower
    (fun _ hv => upperSwitch_radialB_pointwise (by linarith) hv.le baselineUpper)
    (upperSwitch_radialWeight_integrable lengthLower)

#print axioms upperSwitchRadialB_mul_hasDerivAt
#print axioms upperSwitch_radialWeight_integrable
#print axioms upperSwitch_radialB_pointwise
#print axioms upperSwitch_radialB_integral_le

end

end ChenSections.MiddleRevised
