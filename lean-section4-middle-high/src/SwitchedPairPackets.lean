import SwitchedPairExpansion

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

def switchedCommonPrincipal (N input radius p : ℕ) : ℝ :=
  if p ∉ switchedMissingPrimes N radius ∧ p ∣ input then 0 else (p : ℝ) - 2

def switchedCommonActive (N input radius p : ℕ) : ℝ :=
  if p ∈ switchedMissingPrimes N radius then 0 else (3 - (p : ℝ)) * switchedCenteredFactor N input p

def switchedExclusiveActive (N input radius p : ℕ) : ℝ :=
  if p ∈ switchedMissingPrimes N radius then 0 else switchedCenteredFactor N input p

private theorem switchedCenteredFactor_sq (N input p : ℕ) :
    switchedCenteredFactor N input p ^ 2 =
      (if p ∣ input then 0 else (p : ℝ) - 2) +
        (3 - (p : ℝ)) * switchedCenteredFactor N input p := by
  by_cases nonunit : p ∣ input
  · simp [switchedCenteredFactor, nonunit]
  · by_cases hit : p ∣ N - input <;> simp [switchedCenteredFactor, nonunit, hit] <;> ring

/-- For each pair of indices the common primes independently enter either
the principal coefficient or the active conductor. The virtual primes have
zero active coefficient and contribute their exact variance in the former. -/
theorem switchedPairProduct_eq_packets (N input radius : ℕ) (first second : Finset ℕ)
    (eligible : first ∪ second ⊆ switchedEligiblePrimes radius) :
    let common := first ∩ second
    let exclusive := (first \ second) ∪ (second \ first)
    switchedPairProduct N input radius first second =
      ∑ selected ∈ common.powerset,
        (∏ p ∈ selected, switchedCommonActive N input radius p) *
        (∏ p ∈ common \ selected, switchedCommonPrincipal N input radius p) *
        ∏ p ∈ exclusive, switchedExclusiveActive N input radius p := by
  intro common exclusive
  have equalUnion : common ∪ exclusive = first ∪ second := by
    ext p
    by_cases firstContains : p ∈ first <;> by_cases secondContains : p ∈ second <;>
      simp [common, exclusive, firstContains, secondContains]
  have notBoth : Disjoint common exclusive := by
    rw [Finset.disjoint_left]
    intro p both oneSide
    obtain ⟨left, right⟩ := mem_inter.mp both
    rcases mem_union.mp oneSide with h | h
    · exact (mem_sdiff.mp h).2 right
    · exact (mem_sdiff.mp h).2 left
  let factor (p : ℕ) := if p ∈ switchedMissingPrimes N radius then
      switchedCenteredMoment p (switchedPairedExponent first second p)
    else switchedCenteredFactor N input p ^ switchedPairedExponent first second p
  change (∏ p ∈ first ∪ second, factor p) = _
  rw [← equalUnion, prod_union notBoth]
  have commonProduct :
      (∏ p ∈ common, factor p) =
        ∏ p ∈ common, (switchedCommonActive N input radius p + switchedCommonPrincipal N input radius p) := by
    apply prod_congr rfl
    intro p both
    obtain ⟨left, right⟩ := mem_inter.mp both
    have large : 2 < p := (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (eligible (mem_union_left _ left))).1
    have exponentTwo : switchedPairedExponent first second p = 2 := by
      simp [switchedPairedExponent, left, right]
    by_cases missing : p ∈ switchedMissingPrimes N radius
    · simp [factor, exponentTwo, missing, switchedCenteredMoment_two large,
        switchedCommonActive, switchedCommonPrincipal]
    · simp only [factor, missing, ite_false, exponentTwo, switchedCommonActive, switchedCommonPrincipal,
        not_false_eq_true, true_and]
      rw [switchedCenteredFactor_sq]
      ring
  have exclusiveProduct :
      (∏ p ∈ exclusive, factor p) = ∏ p ∈ exclusive, switchedExclusiveActive N input radius p := by
    apply prod_congr rfl
    intro p member
    have inUnion : p ∈ first ∪ second := by
      rw [← equalUnion]
      exact mem_union_right _ member
    have large : 2 < p := (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (eligible inUnion)).1
    have exponentOne : switchedPairedExponent first second p = 1 := by
      rcases mem_union.mp member with h | h
      · simp [switchedPairedExponent, (mem_sdiff.mp h).1, (mem_sdiff.mp h).2]
      · simp [switchedPairedExponent, (mem_sdiff.mp h).1, (mem_sdiff.mp h).2]
    by_cases missing : p ∈ switchedMissingPrimes N radius <;>
      simp [factor, exponentOne, missing, switchedCenteredMoment_one large, switchedExclusiveActive]
  rw [commonProduct, exclusiveProduct, Finset.prod_add, Finset.sum_mul]

#print axioms switchedPairProduct_eq_packets

end

end UnifiedSievePilot
