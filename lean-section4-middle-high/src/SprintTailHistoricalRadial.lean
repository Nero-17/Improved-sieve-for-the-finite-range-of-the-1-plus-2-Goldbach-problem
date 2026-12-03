import RevisedUpperShortLateDiscrepancy

namespace ChenSections.SectionFour

open UnifiedSievePilot (sprintTailRadialReciprocalFee sprintTailRadialReciprocalFee_nonneg sprintTailRadial_longFee_scaled)
open MeasureTheory Real Set ChenSections.MiddleRevised

/-- Bound the actual long replacements while retaining the length-dependent reciprocal charge. -/
theorem upperSwitchWideRampedPrincipal_le_with_exact_longCharge [GeneralizedRiemannHypothesis]
    {length : ℝ} (lengthLower : 280 ≤ length) :
    upperSwitchWideRampedPrincipal length ≤ upperSwitchWideContinuousPrimePrincipal length +
      ((3 / 2) * (4 / 27) * 1.4 * 1.3) * (length * sprintTailRadialReciprocalFee ((31 / 96) * length)) := by
  let fee := (4 / 27) * sprintTailRadialReciprocalFee ((31 / 96) * length) * 1.3
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have chargeNonnegative := sprintTailRadialReciprocalFee_nonneg (by positivity : 0 ≤ (31 / 96 : ℝ) * length)
  have feeNonnegative : 0 ≤ fee := by dsimp only [fee]; positivity
  have pointwise (prime : ℕ) :
      upperSwitchWideRampedAtShort length (length - log (prime : ℝ)) / prime ≤
        upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / prime + (1 / prime) * fee := by
    have comparison := div_le_div_of_nonneg_right
      (upperSwitchWide_rampedAtShort_le (center := length - log (prime : ℝ)) lengthLower)
      (Nat.cast_nonneg prime : 0 ≤ (prime : ℝ))
    refine comparison.trans_eq ?_
    dsimp only [fee]
    ring
  have summed := Finset.sum_le_sum (s := upperSwitchShortColumnPrimes length) (fun prime _ => pointwise prime)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at summed
  unfold upperSwitchWideRampedPrincipal upperSwitchWideContinuousPrimePrincipal
  calc
    _ ≤ (3 * length / 2) * ((∑ prime ∈ upperSwitchShortColumnPrimes length,
        upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / (prime : ℝ)) +
          (∑ prime ∈ upperSwitchShortColumnPrimes length, 1 / (prime : ℝ)) * fee) :=
      mul_le_mul_of_nonneg_left summed (by positivity)
    _ ≤ (3 * length / 2) * ((∑ prime ∈ upperSwitchShortColumnPrimes length,
        upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / (prime : ℝ)) + 1.4 * fee) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (upperSwitchWide_shortMass_le lengthLower) feeNonnegative)) (by positivity)
    _ = _ := by dsimp only [fee]; ring

theorem upperSwitchWideRampedPrincipal_le_after_142 [GeneralizedRiemannHypothesis]
    {length : ℝ} (lengthLower : 280 ≤ length) :
    upperSwitchWideRampedPrincipal length ≤ upperSwitchWideContinuousPrimePrincipal length + 0.000000528 := by
  have charge := mul_le_mul_of_nonneg_left (sprintTailRadial_longFee_scaled lengthLower)
    (by norm_num : 0 ≤ ((3 / 2) * (4 / 27) * 1.4 * 1.3 : ℝ))
  exact (upperSwitchWideRampedPrincipal_le_with_exact_longCharge (by linarith only [lengthLower])).trans
    (add_le_add le_rfl (charge.trans (by norm_num)))

theorem upperSwitchWideRampedPrincipal_late_le [GeneralizedRiemannHypothesis] {length : ℝ}
    (lengthLower : 280 ≤ length) :
    upperSwitchWideRampedPrincipal length ≤ 0.27629 - 1.345 / length := by
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have short := upperSwitch_late_shortReplacement lengthLower
  have radial := upperSwitchRadial_integral_bound (show 90 ≤ length by linarith only [lengthLower])
  have slack : (0 : ℝ) ≤ 0.000217 / length := by positivity
  calc
    _ ≤ upperSwitchWideContinuousPrimePrincipal length + 0.000000528 :=
      upperSwitchWideRampedPrincipal_le_after_142 lengthLower
    _ ≤ (6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperSwitchRadialB (1 - v / length)) +
        0.018033 / length) + 0.000000528 := add_le_add short le_rfl
    _ ≤ ((0.276287 - 1.36325 / length) + 0.018033 / length) + 0.000000528 :=
      add_le_add (add_le_add radial le_rfl) le_rfl
    _ = (0.27629 - 1.345 / length) + (-0.000002472 - 0.000217 / length) := by ring
    _ ≤ _ := add_le_of_nonpos_right (by linarith only [slack])


#print axioms upperSwitchWideRampedPrincipal_late_le

end ChenSections.SectionFour
