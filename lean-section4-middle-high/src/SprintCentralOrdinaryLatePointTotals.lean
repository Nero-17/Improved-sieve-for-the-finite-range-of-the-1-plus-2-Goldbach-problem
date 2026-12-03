import SprintCentralOrdinaryLateGroupDraw
import SprintCentralOrdinaryLateEnvelopeBridge
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped Classical BigOperators

open private centralLastGroup_set_eq from SprintCentralOrdinaryLastPrimeMass

noncomputable section

def centralOrdinaryLateSampledMain (coordinates : Finset ℕ) (length : ℝ)
    (points : ↥coordinates → ℝ) : ℝ :=
  centralOrdinaryLateSampledGroup coordinates length 0 points +
    centralOrdinaryLateSampledGroup coordinates length 1 points +
    centralOrdinaryLateSampledGroup coordinates length 2 points +
    0.0001455 * centralOrdinaryLateTailShape length

theorem centralOrdinary_late_nonSingleton_point_le [GeneralizedRiemannHypothesis]
    {N : ℕ} (lower : 108 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
    (∀ group : Fin 3, ∀ p ∈ centralLastPrimeGroup group,
      tailDistributionNonSingletonCount N p sample ≤
        centralOrdinaryLastDrawCutoff length p (sample p) * centralOrdinaryLateFinitePrice length group p) →
    (∑ p ∈ coordinates, tailDistributionNonSingletonCount N p sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.998529) * length) * centralOrdinaryLateSampledMain coordinates length points := by
  intro length coordinates points sample unit pointwise
  let large := coordinates.filter (fun p => 251 < p)
  have smallPresent : tailLastPrimeFinite ⊆ coordinates := by
    rw [centralLastGroup_set_eq]
    exact union_subset (centralOrdinary_late_group_present lower 0)
      (union_subset (centralOrdinary_late_group_present lower 1) (centralOrdinary_late_group_present lower 2))
  have exactPartition : tailLastPrimeFinite ∪ large = coordinates := by
    ext p
    simp only [mem_union, large, mem_filter]
    constructor
    · rintro (finite | ⟨present, _⟩)
      · exact smallPresent finite
      · exact present
    · intro present
      by_cases big : 251 < p
      · exact Or.inr ⟨present, big⟩
      · have prime := (mem_filter.mp present).2.2
        have above := (mem_filter.mp present).2.1
        have eleven : 11 ≤ p := by by_contra h; interval_cases p <;> norm_num at prime
        exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), eleven, prime⟩)
  have apart : Disjoint tailLastPrimeFinite large := by
    apply disjoint_left.mpr
    intro p finite big
    have bounded := mem_range.mp (mem_filter.mp finite).1
    have pLarge := (mem_filter.mp big).2
    omega
  have separateFirst : Disjoint (centralLastPrimeGroup 0) (centralLastPrimeGroup 1 ∪ centralLastPrimeGroup 2) := by
    apply disjoint_left.mpr
    intro p first rest
    have firstBound : p ≤ 29 := (mem_filter.mp first).2.2
    rcases mem_union.mp rest with next | last
    · have lower : 31 ≤ p := (mem_filter.mp next).2.1
      omega
    · have lower : 59 ≤ p := (mem_filter.mp last).2.1
      omega
  have separateRest : Disjoint (centralLastPrimeGroup 1) (centralLastPrimeGroup 2) := by
    apply disjoint_left.mpr
    intro p second third
    have small : p ≤ 53 := (mem_filter.mp second).2.2
    have big : 59 ≤ p := (mem_filter.mp third).2.1
    omega
  have first := centralOrdinary_late_group_point_le (N := N) 0 points (pointwise 0)
  have second := centralOrdinary_late_group_point_le (N := N) 1 points (pointwise 1)
  have third := centralOrdinary_late_group_point_le (N := N) 2 points (pointwise 2)
  have tail := centralOrdinary_late_largeLast_sum lower sample unit
  let term (p : ℕ) := tailDistributionNonSingletonCount N p sample *
    sprintTailTerminalChildMass (tailLastPrimeChildren p)
  have partitioned :
      (∑ p ∈ coordinates, term p) =
        ((∑ p ∈ centralLastPrimeGroup 0, term p) +
          ((∑ p ∈ centralLastPrimeGroup 1, term p) + (∑ p ∈ centralLastPrimeGroup 2, term p))) +
        (∑ p ∈ large, term p) := by
    nth_rw 1 [← exactPartition]
    rw [sum_union apart, centralLastGroup_set_eq, sum_union separateFirst, sum_union separateRest]
  change (∑ p ∈ coordinates, term p) ≤ _
  rw [partitioned]
  refine (add_le_add (add_le_add first (add_le_add second third)) tail).trans_eq ?_
  unfold centralOrdinaryLateSampledMain
  ring

theorem centralOrdinary_late_nonSingleton_average {length : ℝ} (lower : 108 ≤ length) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    Integrable (centralOrdinaryLateSampledMain coordinates length) (uniformLabelDraws coordinates) ∧
      (∫ points, centralOrdinaryLateSampledMain coordinates length points ∂uniformLabelDraws coordinates) ≤
        (CentralLateAPExpression.groupCost (decide (134 ≤ length)) 0).evaluate length +
        (CentralLateAPExpression.groupCost (decide (134 ≤ length)) 1).evaluate length +
        (CentralLateAPExpression.groupCost (decide (134 ≤ length)) 2).evaluate length +
        CentralLateAPExpression.tailCost.evaluate length := by
  intro coordinates
  letI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
  obtain ⟨firstIntegrable, first⟩ := centralOrdinary_late_group_average lower 0
  obtain ⟨secondIntegrable, second⟩ := centralOrdinary_late_group_average lower 1
  obtain ⟨thirdIntegrable, third⟩ := centralOrdinary_late_group_average lower 2
  change Integrable (centralOrdinaryLateSampledGroup coordinates length 0) (uniformLabelDraws coordinates) at firstIntegrable
  change Integrable (centralOrdinaryLateSampledGroup coordinates length 1) (uniformLabelDraws coordinates) at secondIntegrable
  change Integrable (centralOrdinaryLateSampledGroup coordinates length 2) (uniformLabelDraws coordinates) at thirdIntegrable
  have constant := (integrable_const (0.0001455 * centralOrdinaryLateTailShape length) :
    Integrable (fun _ => 0.0001455 * centralOrdinaryLateTailShape length) (uniformLabelDraws coordinates))
  have firstSum : Integrable (fun points =>
      centralOrdinaryLateSampledGroup coordinates length 0 points +
        centralOrdinaryLateSampledGroup coordinates length 1 points) (uniformLabelDraws coordinates) :=
    firstIntegrable.add secondIntegrable
  have allGroups : Integrable (fun points =>
      centralOrdinaryLateSampledGroup coordinates length 0 points +
        centralOrdinaryLateSampledGroup coordinates length 1 points +
        centralOrdinaryLateSampledGroup coordinates length 2 points) (uniformLabelDraws coordinates) :=
    firstSum.add thirdIntegrable
  refine ⟨allGroups.add constant, ?_⟩
  have univ : (uniformLabelDraws coordinates).real Set.univ = 1 := by simp
  unfold centralOrdinaryLateSampledMain
  rw [integral_add allGroups constant, integral_add firstSum thirdIntegrable,
    integral_add firstIntegrable secondIntegrable, integral_const, univ, one_smul]
  rw [centralOrdinary_late_groupPrice_eval lower 0] at first
  rw [centralOrdinary_late_groupPrice_eval lower 1] at second
  rw [centralOrdinary_late_groupPrice_eval lower 2] at third
  rw [centralOrdinary_late_tailPrice_eval lower]
  exact add_le_add (add_le_add (add_le_add first second) third) le_rfl

#print axioms centralOrdinary_late_nonSingleton_point_le
#print axioms centralOrdinary_late_nonSingleton_average

end
end UnifiedSievePilot
