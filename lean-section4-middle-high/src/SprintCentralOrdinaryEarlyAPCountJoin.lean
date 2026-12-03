import SprintCentralOrdinaryEarlyAPIntegral
import SprintCentralOrdinaryEarlyAPResidual
import SprintCentralOrdinaryLateAPAbsolute

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped BigOperators

noncomputable section

theorem centralLateAbsoluteColumns_eq_root_marked (N : ℕ)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) :
    centralLateAbsoluteColumns N points =
      |centralLateAPRootPoint N points| +
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N, |centralLateAPMarkedPoint N mark points|) / 2 := rfl

/-- Insert the physical sampled-count majorant into the uniform AP average.
Its mean and pointwise bound are the two outlets of the count calculation. -/
theorem centralOrdinaryEarly_signed_of_actualCount {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (sampled : (↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) → ℝ)
    (integrable : Integrable sampled (uniformLabelDraws _))
    (nonnegative : ∀ points, 0 ≤ sampled points)
    (average : 224.585 * (∫ points, sampled points ∂uniformLabelDraws _) ≤
      centralEarlyOrdinaryAPEnvelope (log (N : ℝ)) - 0.000746 * exp (-0.14 * (log (N : ℝ) - 90)))
    (countBound :
      let length := log (N : ℝ)
      let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
      ∀ points : ↥coordinates → ℝ,
      let sample := sieveSample coordinates points
      (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
      (∑ p ∈ coordinates, tailDistributionAllCount N p sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.9963) * length) * sampled points)
    (rawPointwise :
      let length := log (N : ℝ)
      let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
      ∀ points : ↥coordinates → ℝ,
      let sample := sieveSample coordinates points
      (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
      |centralLateAPRootPoint N points| +
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N, |centralLateAPMarkedPoint N mark points|) / 2 ≤
        ((5 / 2 : ℝ) * sqrt (N : ℝ) * centralEarlyConductorDiscount length) *
          (∑ p ∈ coordinates,
            tailDistributionAllCount N p sample * sprintTailTerminalChildMass (tailLastPrimeChildren p)) +
          ((exp (0.477 * length) + 1) * tailDistributionSecondaryUnit length +
            (sqrt (N : ℝ) * ((centralEarlyTestedSlope : ℝ) * length)) * (24 * exp ((21 / 80) * length)))) :
    -((0.00908610 + (log (N : ℝ) - 90) / 18 * (0.01217801 - 0.00908610)) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let multiplier := (5 / 2 : ℝ) * sqrt (N : ℝ) * centralEarlyConductorDiscount length
  have multiplierNonnegative : 0 ≤ multiplier := by
    have main : 0 ≤ multiplier * exp ((centralEarlyTestedSlope : ℝ) * length) :=
      centralEarlyAPMainFactor_nonneg lower
    rw [mul_comm multiplier] at main
    exact nonneg_of_mul_nonneg_right main (exp_pos _)
  refine centralOrdinaryEarly_signed_of_pointwise lower upper sampled integrable
    (Filter.Eventually.of_forall nonnegative) average (centralEarlyAPResidual_normalized_le lower upper) ?_
  refine (ordinaryDraws_unit_ae coordinates).mono ?_
  intro points unit
  rw [centralLateAbsoluteColumns_eq_root_marked]
  refine (rawPointwise points unit).trans (add_le_add ?_ le_rfl)
  have count := countBound points unit
  have paid := mul_le_mul_of_nonneg_left count multiplierNonnegative
  convert paid using 1
  unfold centralEarlyAPMainFactor multiplier
  change _ = _ * (exp (((19 / 40) / 0.9963) * length) * sampled points)
  have slope : (centralEarlyTestedSlope : ℝ) = (19 / 40) / 0.9963 := by norm_num [centralEarlyTestedSlope]
  rw [slope]
  ring

#print axioms centralOrdinaryEarly_signed_of_actualCount

end
end UnifiedSievePilot
