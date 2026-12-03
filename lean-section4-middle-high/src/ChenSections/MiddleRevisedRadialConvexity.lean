import ChenSections.MiddleRevisedRadialDensity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

open Filter Set

namespace ChenSections.MiddleRevised

noncomputable section

private def gateLog (total gate : ℝ) : ℝ := Real.log (total - gate) - Real.log gate

private theorem gateLog_hasDerivAt {total gate : ℝ} (positive : 0 < gate) (below : gate < total) :
    HasDerivAt (gateLog total) (-(total - gate)⁻¹ - gate⁻¹) gate := by
  have shifted : HasDerivAt (fun x : ℝ => total - x) (-1) gate :=
    (hasDerivAt_id' gate).const_sub total
  have logShifted : HasDerivAt (fun x : ℝ => Real.log (total - x)) (-(total - gate)⁻¹) gate := by
    simpa only [div_eq_mul_inv, neg_one_mul] using shifted.log (sub_ne_zero.mpr below.ne')
  unfold gateLog
  exact logShifted.fun_sub (Real.hasDerivAt_log positive.ne')

private theorem gateLog_deriv_hasDerivAt {total gate : ℝ} (interior : gate ∈ Ioo 0 total) :
    HasDerivAt (deriv (gateLog total)) ((gate⁻¹)^2 - ((total - gate)⁻¹)^2) gate := by
  have shifted : HasDerivAt (fun x : ℝ => total - x) (-1) gate :=
    (hasDerivAt_id' gate).const_sub total
  have derivative := (((hasDerivAt_inv (sub_ne_zero.mpr interior.2.ne')).comp gate shifted).neg).sub
    (hasDerivAt_inv interior.1.ne')
  have value : -(-((total - gate) ^ 2)⁻¹ * (-1)) - (-(gate ^ 2)⁻¹) =
      (gate⁻¹)^2 - ((total - gate)⁻¹)^2 := by
    simp only [inv_pow]
    ring
  have agrees := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds interior)
    (fun x hx => (gateLog_hasDerivAt hx.1 hx.2).deriv)
  exact (value ▸ derivative).congr_of_eventuallyEq agrees

private theorem gateLog_convex {total : ℝ} (positive : 0 < total) :
    ConvexOn ℝ (Ioc 0 (total / 2)) (gateLog total) := by
  have inside {gate : ℝ} (atMostHalf : gate ∈ Ioc (0 : ℝ) (total / 2)) : gate ∈ Ioo 0 total :=
    ⟨atMostHalf.1, by linarith [atMostHalf.2]⟩
  have first {gate : ℝ} (atMostHalf : gate ∈ Ioc (0 : ℝ) (total / 2)) :=
    gateLog_hasDerivAt (inside atMostHalf).1 (inside atMostHalf).2
  apply convexOn_of_deriv2_nonneg (convex_Ioc _ _)
  · exact fun x hx => (first hx).continuousAt.continuousWithinAt
  · exact fun x hx => (first (interior_subset hx)).differentiableAt.differentiableWithinAt
  · exact fun x hx =>
      (gateLog_deriv_hasDerivAt (inside (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have within : x ∈ Ioc 0 (total / 2) := interior_subset hx
    change 0 ≤ deriv (deriv (gateLog total)) x
    rw [(gateLog_deriv_hasDerivAt (inside within)).deriv]
    have inverseOrder : (total - x)⁻¹ ≤ x⁻¹ :=
      inv_anti₀ within.1 (by linarith [within.2])
    have inverseNonneg : 0 ≤ (total - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (inside within).2.le)
    exact sub_nonneg.mpr (pow_le_pow_left₀ inverseNonneg inverseOrder 2)

private theorem gateLog_antitone {total : ℝ} (positive : 0 < total) :
    AntitoneOn (gateLog total) (Ioc 0 (total / 2)) := by
  intro x hx y hy ordered
  apply sub_le_sub
  · exact Real.log_le_log (by linarith [hy.2]) (sub_le_sub_left ordered total)
  · exact Real.log_le_log hx.1 ordered

private theorem convex_clamped_gateLog {total : ℝ} (positive : 0 < total) :
    ConvexOn ℝ (Ioi 0) (fun gate => gateLog total (min gate (total / 2))) := by
  have inRange {gate : ℝ} (gatePos : 0 < gate) : min gate (total / 2) ∈ Ioc 0 (total / 2) :=
    ⟨lt_min gatePos (by linarith), min_le_right _ _⟩
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy left right leftNonneg rightNonneg sum
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  have interiorCombination : 0 < left * x + right * y := by
    have h := (convex_Ioi (0 : ℝ)) hx hy leftNonneg rightNonneg sum
    simpa only [Set.mem_Ioi, smul_eq_mul] using h
  have lower : left * min x (total / 2) + right * min y (total / 2) ≤
      min (left * x + right * y) (total / 2) := by
    apply le_min
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) leftNonneg)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) rightNonneg)
    · calc
        _ ≤ left * (total / 2) + right * (total / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) leftNonneg)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) rightNonneg)
        _ = _ := by rw [← add_mul, sum, one_mul]
  have combinationInRange : left * min x (total / 2) + right * min y (total / 2) ∈ Ioc 0 (total / 2) := by
    simpa only [smul_eq_mul] using
      (convex_Ioc (0 : ℝ) (total / 2)) (inRange hx) (inRange hy) leftNonneg rightNonneg sum
  exact ((gateLog_antitone positive) combinationInRange (inRange interiorCombination) lower).trans
    ((gateLog_convex positive).2 (inRange hx) (inRange hy) leftNonneg rightNonneg sum)

private theorem diagonal_eq_clamped_gateLog {total gate : ℝ} (gatePos : 0 < gate) :
    longGateDensity total gate gate =
      (2 / total) * gateLog total (min gate (total / 2)) := by
  by_cases support : gate + gate < total
  · have below : gate < total := by linarith
    rw [longGateDensity, ite_eq_left support, min_eq_left (by linarith), gateLog, ← div_mul_div_comm,
      Real.log_mul (div_ne_zero (sub_ne_zero.mpr below.ne') gatePos.ne')
        (div_ne_zero (sub_ne_zero.mpr below.ne') gatePos.ne'),
      Real.log_div (sub_ne_zero.mpr below.ne') gatePos.ne']
    ring
  · rw [longGateDensity, ite_eq_right support, min_eq_right (by linarith [le_of_not_gt support]), gateLog,
      show total - total / 2 = total / 2 by ring, sub_self, mul_zero]

/-- A diagonal radial density is convex in the positive gate, including where it vanishes. -/
theorem longGateDensity_diagonal_convex {total : ℝ} (positive : 0 < total) :
    ConvexOn ℝ (Ioi 0) (fun gate => longGateDensity total gate gate) := by
  have scaled := (convex_clamped_gateLog positive).smul
    (show 0 ≤ (2 : ℝ) / total from div_nonneg (by norm_num) positive.le)
  exact scaled.congr (fun gate hg => (diagonal_eq_clamped_gateLog hg).symm)

/-- A diagonal radial density remains continuous where the gate leaves its support. -/
theorem longGateDensity_diagonal_continuousOn {total : ℝ} (totalPos : 0 < total) :
    ContinuousOn (fun gate => longGateDensity total gate gate) (Ioi 0) := by
  have clampContinuous : Continuous (fun gate : ℝ => min gate (total / 2)) :=
    continuous_id.min continuous_const
  have shiftedContinuous : Continuous (fun gate : ℝ => total - min gate (total / 2)) :=
    continuous_const.sub clampContinuous
  refine ContinuousOn.congr (f := fun gate => (2 / total) * gateLog total (min gate (total / 2)))
    ?_ (fun _ hg => diagonal_eq_clamped_gateLog hg)
  intro gate hg
  have clampedPos : 0 < min gate (total / 2) := lt_min hg (by linarith)
  have shiftedPos : 0 < total - min gate (total / 2) := by linarith [min_le_right gate (total / 2)]
  have left : ContinuousAt (fun y : ℝ => Real.log (total - min y (total / 2))) gate :=
    (Real.continuousAt_log shiftedPos.ne').comp
      (f := fun y : ℝ => total - min y (total / 2)) (x := gate) shiftedContinuous.continuousAt
  have right : ContinuousAt (fun y : ℝ => Real.log (min y (total / 2))) gate :=
    (Real.continuousAt_log clampedPos.ne').comp
      (f := fun y : ℝ => min y (total / 2)) (x := gate) clampContinuous.continuousAt
  exact (continuousAt_const.mul (left.sub right)).continuousWithinAt

#print axioms longGateDensity_diagonal_convex
#print axioms longGateDensity_diagonal_continuousOn

end

end ChenSections.MiddleRevised
