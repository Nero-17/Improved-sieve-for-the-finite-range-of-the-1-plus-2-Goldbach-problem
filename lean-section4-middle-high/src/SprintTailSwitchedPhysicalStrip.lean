import SwitchedPairExpansion
import SwitchedPacketMass

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

/-- Strip virtual primes from the physical square before expanding the head.
Unequal missing supports vanish. Each retained common missing prime pays
exactly one divisor weight. -/
theorem sprintTailSwitched_physical_pair_strip (N input radius : ℕ) (first second : Finset ℕ) :
    let missing := switchedMissingPrimes N radius
    let removed := first ∩ missing
    switchedDivisorWeight first * switchedDivisorWeight second *
        switchedPairProduct N input radius first second =
      if removed = second ∩ missing then
        switchedDivisorWeight removed *
          (switchedDivisorWeight (first \ missing) * switchedDivisorWeight (second \ missing) *
            switchedPairProduct N input radius (first \ missing) (second \ missing))
      else 0 := by
  intro missing removed
  by_cases same : removed = second ∩ missing
  · rw [if_pos same]
    have parts (factors : Finset ℕ) : (factors ∩ missing) ∪ (factors \ missing) = factors := by
      ext p
      by_cases belongs : p ∈ missing <;> simp [belongs]
    have disjoint (factors : Finset ℕ) : Disjoint removed (factors \ missing) :=
      Finset.disjoint_left.mpr fun _ inRemoved inDifference => (mem_sdiff.mp inDifference).2 (mem_inter.mp inRemoved).2
    have partition : removed ∪ ((first \ missing) ∪ (second \ missing)) = first ∪ second := by
      ext p
      by_cases inMissing : p ∈ missing
      · have agreements : p ∈ first ↔ p ∈ second := by
          have sameMembership := congrArg (fun set : Finset ℕ => p ∈ set) same
          simpa [removed, inMissing] using sameMembership
        simp [removed, inMissing, ← agreements]
      · simp [removed, inMissing]
    have disjointUnion : Disjoint removed ((first \ missing) ∪ (second \ missing)) :=
      Finset.disjoint_left.mpr fun p inRemoved inUnion =>
        (mem_union.mp inUnion).elim (fun left => (Finset.disjoint_left.mp (disjoint first)) inRemoved left)
          (fun right => (Finset.disjoint_left.mp (disjoint second)) inRemoved right)
    have firstWeight : switchedDivisorWeight first = switchedDivisorWeight removed *
        switchedDivisorWeight (first \ missing) := by
      conv_lhs => rw [← parts first]
      unfold switchedDivisorWeight
      rw [prod_union (disjoint first)]
    have secondWeight : switchedDivisorWeight second = switchedDivisorWeight removed *
        switchedDivisorWeight (second \ missing) := by
      conv_lhs => rw [← parts second]
      unfold switchedDivisorWeight
      rw [prod_union (same ▸ disjoint second), ← same]
    have removedLarge (p : ℕ) (member : p ∈ removed) : 2 < p := by
      have inMissing := (mem_inter.mp member).2
      exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec (mem_filter.mp inMissing).1).1
    have moments : switchedPairProduct N input radius first second =
        (∏ p ∈ removed, ((p : ℝ) - 2)) *
          switchedPairProduct N input radius (first \ missing) (second \ missing) := by
      unfold switchedPairProduct
      rw [← partition, prod_union disjointUnion]
      congr 1
      · apply prod_congr rfl
        intro p member
        have both := mem_inter.mp member
        have other := (mem_inter.mp (same ▸ member : p ∈ second ∩ missing)).1
        simp [missing, both.2, both.1, other, switchedPairedExponent, switchedCenteredMoment_two (removedLarge p member)]
      · apply prod_congr rfl
        intro p member
        have notMissing : p ∉ missing := (mem_union.mp member).elim
          (fun h => (mem_sdiff.mp h).2) (fun h => (mem_sdiff.mp h).2)
        simp [missing, notMissing, switchedPairedExponent]
    rw [firstWeight, secondWeight, moments]
    have cancel := switchedWeight_cancel removed removedLarge
    calc
      _ = (switchedDivisorWeight removed * ∏ p ∈ removed, ((p : ℝ) - 2)) *
        (switchedDivisorWeight removed * (switchedDivisorWeight (first \ missing) *
          switchedDivisorWeight (second \ missing) *
            switchedPairProduct N input radius (first \ missing) (second \ missing))) := by ring
      _ = _ := by rw [cancel, one_mul]
  · rw [if_neg same]
    have asymmetric : ∃ p ∈ missing, (p ∈ first ∧ p ∉ second) ∨ (p ∈ second ∧ p ∉ first) := by
      by_contra! absent
      apply same
      ext p
      by_cases member : p ∈ missing
      · have agreement := absent p member
        simp only [removed, mem_inter, member, and_true]
        exact ⟨agreement.1, agreement.2⟩
      · simp [removed, member]
    obtain ⟨p, inMissing, difference⟩ := asymmetric
    rw [switchedPairProduct_zero_of_missing_asymmetric inMissing difference, mul_zero]

#print axioms sprintTailSwitched_physical_pair_strip

end

end UnifiedSievePilot
