import SprintCentralIntegralCover

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

/-- The numerator in the marked integral is increasing as the mark
lowers the residual level. The reciprocal mark belongs to the measure in
Abel summation. -/
theorem markedAbelWeight_monotone (mass : FirstRejectionMass) {cutoff : ℝ}
    (positive : 0 < cutoff) (atMostOne : cutoff ≤ 1) :
    Monotone (fun mark => 1 + mass.tested (markedCapacity cutoff mark) (1 / cutoff) / cutoff) := by
  intro left right ordered
  have topAtLeastOne : 1 ≤ 1 / cutoff :=
    (le_div_iff₀ positive).mpr (by simpa using atMostOne)
  have costOrder := mass.tested_capacity _ topAtLeastOne
    (markedCapacity_antitone positive ordered)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right costOrder positive.le)

/-- The marked payment is integrable on any positive closed interval. -/
theorem markedAbelWeight_div_intervalIntegrable (mass : FirstRejectionMass)
    {cutoff left right : ℝ} (positive : 0 < cutoff) (atMostOne : cutoff ≤ 1)
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    IntervalIntegrable
      (fun mark => (1 + mass.tested (markedCapacity cutoff mark) (1 / cutoff) / cutoff) /
        (2 * mark)) volume left right := by
  have numerator := (markedAbelWeight_monotone mass positive atMostOne).intervalIntegrable
    (μ := volume) (a := left) (b := right)
  have denominator : Continuous (fun mark : ℝ => 2 * mark) := by fun_prop
  have reciprocal : ContinuousOn (fun mark : ℝ => (2 * mark)⁻¹) (uIcc left right) := by
    apply denominator.continuousOn.inv₀
    intro mark membership
    rw [uIcc_of_le ordered] at membership
    exact (mul_pos (by norm_num : (0 : ℝ) < 2)
      (leftPositive.trans_le membership.1)).ne'
  simpa only [div_eq_mul_inv, Pi.mul_apply] using numerator.mul_continuousOn reciprocal

#print axioms markedAbelWeight_monotone
#print axioms markedAbelWeight_div_intervalIntegrable

end UnifiedSievePilot.SprintCentralIntegral
