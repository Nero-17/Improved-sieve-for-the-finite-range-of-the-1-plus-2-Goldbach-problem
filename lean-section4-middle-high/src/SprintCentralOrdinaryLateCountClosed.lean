import SprintCentralOrdinaryLateCountJoin
import SprintCentralOrdinaryLateElementaryGroups
import SprintCentralOrdinarySingletonActual

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

noncomputable section

/-- Full actual pointwise tested family, after pricing the three finite
last-prime groups, the prime tail, and the two singleton populations. -/
theorem centralOrdinary_late_allCount_actual [GeneralizedRiemannHypothesis]
    {N : ℕ} (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
    (∑ p ∈ coordinates, tailDistributionAllCount N p sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.998529) * length) * centralOrdinaryLateSampledTotal coordinates length points := by
  intro length coordinates points sample unit
  exact centralOrdinary_late_allCount_point_le lower points unit
    (fun _ _ hp => centralOrdinary_late_finite_actual lower upper hp sample unit)
    (centralOrdinary_lateSingletonActual_le lower sample unit)

#print axioms centralOrdinary_late_allCount_actual

end
end UnifiedSievePilot
