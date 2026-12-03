import SprintCentralOrdinaryLatePointTotals
import SprintCentralOrdinarySingletonActualSplit
import SprintTailDistributionMainCount

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped BigOperators

noncomputable section

def centralOrdinaryLateSampledTotal (coordinates : Finset ℕ) (length : ℝ)
    (points : ↥coordinates → ℝ) : ℝ :=
  centralOrdinaryLateSampledMain coordinates length points + CentralLateAPExpression.singletonCost.evaluate length

theorem centralOrdinary_late_allCount_point_le [GeneralizedRiemannHypothesis]
    {N : ℕ} (lower : 108 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
    (∀ group : Fin 3, ∀ p ∈ centralLastPrimeGroup group,
      tailDistributionNonSingletonCount N p sample ≤
        centralOrdinaryLastDrawCutoff length p (sample p) * centralOrdinaryLateFinitePrice length group p) →
    (∑ p ∈ coordinates,
      ((tailDistributionSingletonRootCount N p sample : ℝ) +
        (tailDistributionSingletonMarkCount N p sample : ℝ) / 2) *
          sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.998529) * length) * CentralLateAPExpression.singletonCost.evaluate length →
    (∑ p ∈ coordinates, tailDistributionAllCount N p sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.998529) * length) * centralOrdinaryLateSampledTotal coordinates length points := by
  intro length coordinates points sample unit finite singleton
  have emit := centralOrdinary_late_nonSingleton_point_le lower points unit finite
  have split (last : ℕ) (_ : last ∈ coordinates) :
      tailDistributionAllCount N last sample * sprintTailTerminalChildMass (tailLastPrimeChildren last) =
        tailDistributionNonSingletonCount N last sample * sprintTailTerminalChildMass (tailLastPrimeChildren last) +
          ((tailDistributionSingletonRootCount N last sample : ℝ) +
            (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
              sprintTailTerminalChildMass (tailLastPrimeChildren last) := by
    unfold tailDistributionAllCount
    rw [centralOrdinary_late_fiber_split_singleton sample]
    unfold tailDistributionNonSingletonCount tailDistributionUnmarkedRank tailDistributionMarkedRank
    norm_num
    ring
  rw [sum_congr rfl split, sum_add_distrib]
  refine (add_le_add emit singleton).trans_eq ?_
  unfold centralOrdinaryLateSampledTotal
  ring

theorem centralOrdinary_late_allCount_average {length : ℝ} (lower : 108 ≤ length) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    Integrable (centralOrdinaryLateSampledTotal coordinates length) (uniformLabelDraws coordinates) ∧
      (∫ points, centralOrdinaryLateSampledTotal coordinates length points ∂uniformLabelDraws coordinates) ≤
        (CentralLateAPExpression.groupCost (decide (134 ≤ length)) 0).evaluate length +
        (CentralLateAPExpression.groupCost (decide (134 ≤ length)) 1).evaluate length +
        (CentralLateAPExpression.groupCost (decide (134 ≤ length)) 2).evaluate length +
        CentralLateAPExpression.tailCost.evaluate length +
        CentralLateAPExpression.singletonCost.evaluate length := by
  intro coordinates
  letI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
  obtain ⟨mainIntegrable, main⟩ := centralOrdinary_late_nonSingleton_average lower
  change Integrable (centralOrdinaryLateSampledMain coordinates length) (uniformLabelDraws coordinates) at mainIntegrable
  have singletonIntegrable := (integrable_const (CentralLateAPExpression.singletonCost.evaluate length) :
    Integrable (fun _ => CentralLateAPExpression.singletonCost.evaluate length) (uniformLabelDraws coordinates))
  refine ⟨mainIntegrable.add singletonIntegrable, ?_⟩
  have univ : (uniformLabelDraws coordinates).real Set.univ = 1 := by simp
  unfold centralOrdinaryLateSampledTotal
  rw [integral_add mainIntegrable singletonIntegrable, integral_const, univ, one_smul]
  exact add_le_add main le_rfl

#print axioms centralOrdinary_late_allCount_point_le
#print axioms centralOrdinary_late_allCount_average

end
end UnifiedSievePilot
