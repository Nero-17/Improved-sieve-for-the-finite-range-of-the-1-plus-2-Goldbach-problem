import SprintTailDistributionSmallActual
import SprintTailDistributionSingletonPhysical

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def tailDistributionAllCount (N last : ℕ) (sample : ℕ → ℝ) : ℝ :=
  (tailDistributionPreviousFiber N 1 last sample).card +
    ((tailDistributionMarkedFiber N last sample).card : ℝ) / 2

private theorem tailDistributionChildMass_nonneg (last : ℕ) :
    0 ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) := by
  unfold sprintTailTerminalChildMass
  apply add_nonneg (abs_nonneg _)
  apply sum_nonneg
  intro p hp
  have large : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
  unfold ordinaryPrimeDensity
  exact sub_nonneg.mpr ((div_le_one (by linarith only [large])).mpr (by linarith only [large]))

/-- Sum the exact true non-singleton terminal counts over the finite and
infinite last-prime ranges. -/
theorem tailDistributionNonSingleton_main_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ)
    (unit : ∀ p, 0 ≤ sieveSample _ points p ∧ sieveSample _ points p ≤ 1) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    let sample := sieveSample coordinates points
    (∑ last ∈ coordinates, tailDistributionNonSingletonCount N last sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren last)) ≤
      exp (((19 / 40) / 0.9986) * length) *
        (tailDistributionFiniteMass coordinates points *
          sprintTailTerminalSmallPrimeShape ((19 / 40) / 0.9986) length +
          0.000162 * sprintTailTerminalLargePrimeShape length) := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let sample := sieveSample coordinates points
  let effective : ℝ := (19 / 40) / 0.9986
  let large := coordinates.filter (fun r => 251 < r)
  let count := fun r => tailDistributionNonSingletonCount N r sample
  let mass := fun r => sprintTailTerminalChildMass (tailLastPrimeChildren r)
  have physicalSmall : tailLastPrimeFinite ⊆ coordinates := by
    intro r hr
    obtain ⟨bound, lower, prime⟩ := mem_filter.mp hr
    have rUpper : (r : ℝ) ≤ 14938 := by exact_mod_cast (show r ≤ 14938 by have small := mem_range.mp bound; omega)
    have cutoff := (Nat.le_floor_iff (exp_pos _).le).mpr (rUpper.trans (tailDistributionAfterHead_cutoffLarge tail))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le cutoff), by omega, prime⟩
  have smallOrLarge : tailLastPrimeFinite ∪ large = coordinates := by
    ext r
    simp only [mem_union, large, mem_filter]
    constructor
    · rintro (small | ⟨inside, _⟩)
      · exact physicalSmall small
      · exact inside
    · intro inside
      by_cases big : 251 < r
      · exact Or.inr ⟨inside, big⟩
      · have prime := (mem_filter.mp inside).2.2
        have above := (mem_filter.mp inside).2.1
        have eleven : 11 ≤ r := by by_contra h; interval_cases r <;> norm_num at prime
        exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), eleven, prime⟩)
  have apart : Disjoint tailLastPrimeFinite large := by
    apply disjoint_left.mpr
    intro r finite big
    have high := (mem_filter.mp big).2
    have small := mem_range.mp (mem_filter.mp finite).1
    omega
  have countNonneg (r : ℕ) : 0 ≤ count r := by unfold count tailDistributionNonSingletonCount; positivity
  have small := sprintTailTerminal_smallPrime_fiber_sum (length := length) (effective := effective)
    tailLastPrimeFinite count mass (fun r => (tailLastPrimeHarmonicWeight r : ℝ))
    (tailDistributionSampleCharge sample) (fun r _ => countNonneg r)
    (fun r hr => by
      rw [tail_lastPrimeHarmonicWeight_real (mem_filter.mp hr).2.2 (mem_filter.mp hr).2.1]
      exact tailDistributionChildMass_nonneg r)
    (fun r hr => by
      rw [tail_lastPrimeHarmonicWeight_real (mem_filter.mp hr).2.2 (mem_filter.mp hr).2.1])
    (fun r hr => tailDistributionSmallActual_fiber tail hr (physicalSmall hr) sample unit)
  have long := sprintTailTerminal_largePrime_fiber_sum (length := length) (effective := effective) large tail
    (fun r hr => ⟨(mem_filter.mp (mem_filter.mp hr).1).2.2, (mem_filter.mp hr).2⟩)
    count mass (fun r _ => countNonneg r) (fun _ _ => tailDistributionChildMass_primeCounting)
    (fun r hr => tailDistributionLargeActual_fiber tail (mem_filter.mp hr).2 (mem_filter.mp hr).1 sample unit)
  change (∑ r ∈ coordinates, count r * mass r) ≤ _
  rw [← smallOrLarge, sum_union apart]
  refine (add_le_add small long).trans_eq ?_
  unfold tailDistributionFiniteMass tailDistributionSampleCharge sample
  ring

#print axioms tailDistributionNonSingleton_main_le

theorem tailDistributionMainCount_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ)
    (unit : ∀ p, 0 ≤ sieveSample _ points p ∧ sieveSample _ points p ≤ 1) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    let sample := sieveSample coordinates points
    let effective : ℝ := (19 / 40) / 0.9986
    (∑ last ∈ coordinates, tailDistributionAllCount N last sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren last)) + 24 * exp ((21 / 80) * length) ≤
      exp (effective * length) *
        (tailDistributionFiniteMass coordinates points * sprintTailTerminalSmallPrimeShape effective length +
          0.000162 * sprintTailTerminalLargePrimeShape length + sprintTailTerminalSingletonShape effective length) := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let sample := sieveSample coordinates points
  let mass := fun r => sprintTailTerminalChildMass (tailLastPrimeChildren r)
  let effective : ℝ := (19 / 40) / 0.9986
  let singleton := fun r => (tailDistributionSingletonRootCount N r sample : ℝ) +
    (tailDistributionSingletonMarkCount N r sample : ℝ) / 2
  have split (last : ℕ) (_ : last ∈ coordinates) : tailDistributionAllCount N last sample * mass last =
      tailDistributionNonSingletonCount N last sample * mass last + singleton last * mass last := by
    unfold tailDistributionAllCount
    rw [tailDistributionFiberCount_split_singleton tail sample unit]
    unfold tailDistributionNonSingletonCount tailDistributionUnmarkedRank tailDistributionMarkedRank singleton
    norm_num
    ring
  have middle := tailDistributionNonSingleton_main_le tail points unit
  have small := tailDistributionSingleton_combinedCount_le tail sample unit effective
  change (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) + _ ≤ _
  rw [sum_congr rfl split, sum_add_distrib, add_assoc]
  exact (add_le_add middle small).trans_eq (by ring)

#print axioms tailDistributionMainCount_le

end
end UnifiedSievePilot
