import SprintTailSwitchedMissingMass

namespace UnifiedSievePilot

open Finset

noncomputable section

/-- Remove only virtually missing primes from the two Selberg divisors. -/
def sprintTailSwitched_stripMissing (N radius : ℕ) (packet : SwitchedSpectrumPacket) :
    SwitchedSpectrumPacket :=
  let missing := switchedMissingPrimes N radius
  (packet.1, packet.2.1 \ missing, packet.2.2.1 \ missing, packet.2.2.2)

/-- A nonzero nonprincipal packet has no missing active coordinates. The stripped
packet stays admissible, keeps the two exclusive parts, and uniquely determines
the original packet once its removed principal coordinates are restored. -/
theorem sprintTailSwitched_stripMissing_spec {N radius : ℕ} {packet : SwitchedSpectrumPacket}
    (member : packet ∈ switchedSpectrumPackets N radius)
    (noMissing : ∀ p ∈ packet.2.2.2 ∪ ((packet.2.1 \ packet.2.2.1) ∪
      (packet.2.2.1 \ packet.2.1)), p ∉ switchedMissingPrimes N radius) :
    let missing := switchedMissingPrimes N radius
    let removed := ((packet.2.1 ∩ packet.2.2.1) \ packet.2.2.2) ∩ missing
    let stripped := sprintTailSwitched_stripMissing N radius packet
    stripped ∈ switchedSpectrumPackets N radius ∧
      stripped.2.1 \ stripped.2.2.1 = packet.2.1 \ packet.2.2.1 ∧
      stripped.2.2.1 \ stripped.2.1 = packet.2.2.1 \ packet.2.1 ∧
      stripped.2.1 ∪ removed = packet.2.1 ∧ stripped.2.2.1 ∪ removed = packet.2.2.1 ∧
      (∀ p ∈ stripped.2.1 ∪ stripped.2.2.1, ¬p ∣ N) := by
  obtain ⟨head, first, second, selected⟩ := packet
  obtain ⟨headOk, firstOk, secondOk, chosen, nonprincipal⟩ := mem_switchedSpectrumPackets.mp member
  intro missing removed stripped
  have selectedActive (p : ℕ) (inside : p ∈ selected) : p ∉ missing :=
    noMissing p (mem_union_left _ inside)
  have leftActive (p : ℕ) (inside : p ∈ first \ second) : p ∉ missing :=
    noMissing p (mem_union_right _ (mem_union_left _ inside))
  have rightActive (p : ℕ) (inside : p ∈ second \ first) : p ∉ missing :=
    noMissing p (mem_union_right _ (mem_union_right _ inside))
  have keepDifference (left right : Finset ℕ)
      (active : ∀ p ∈ left \ right, p ∉ missing) :
      (left \ missing) \ (right \ missing) = left \ right := by
    ext p
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨inLeft, notMissing⟩, outside⟩
      exact ⟨inLeft, fun inRight => outside ⟨inRight, notMissing⟩⟩
    · rintro ⟨inLeft, outside⟩
      exact ⟨⟨inLeft, active p (mem_sdiff.mpr ⟨inLeft, outside⟩)⟩, fun inRight => outside inRight.1⟩
  have sameLeft := keepDifference first second leftActive
  have sameRight := keepDifference second first rightActive
  have keepDivisor (divisor : Finset ℕ)
      (admissible : divisor ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius) :
      divisor \ missing ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius := by
    obtain ⟨primeSupport, size⟩ := mem_filter.mp admissible
    have contained := mem_powerset.mp primeSupport
    have bound : (∏ p ∈ divisor \ missing, p) ≤ ∏ p ∈ divisor, p :=
      prod_le_prod_of_subset_of_one_le sdiff_subset (fun p inDivisor _ =>
        ((switchedEligiblePrimes_spec (contained inDivisor)).2.2).pos)
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans contained), bound.trans size⟩
  have chosenStripped : selected ⊆ (first \ missing) ∩ (second \ missing) := by
    intro p inSelected
    obtain ⟨inFirst, inSecond⟩ := mem_inter.mp (chosen inSelected)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨inFirst, selectedActive p inSelected⟩,
      mem_sdiff.mpr ⟨inSecond, selectedActive p inSelected⟩⟩
  have reconstruct (left : Finset ℕ)
      (subset : ∀ p ∈ removed, p ∈ left)
      (sameRemoved : ∀ p ∈ left, p ∈ missing → p ∈ removed) :
      (left \ missing) ∪ removed = left := by
    ext p
    constructor
    · intro included
      exact (mem_union.mp included).elim (fun h => (mem_sdiff.mp h).1) (subset p)
    · intro included
      by_cases inMissing : p ∈ missing
      · exact mem_union_right _ (sameRemoved p included inMissing)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨included, inMissing⟩)
  have firstRestore : (first \ missing) ∪ removed = first := by
    apply reconstruct first (fun p included => (mem_inter.mp (mem_sdiff.mp (mem_inter.mp included).1).1).1)
    intro p inFirst inMissing
    have inSecond : p ∈ second := by
      by_contra absent
      exact leftActive p (mem_sdiff.mpr ⟨inFirst, absent⟩) inMissing
    have notSelected : p ∉ selected := fun included => selectedActive p included inMissing
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨inFirst, inSecond⟩, notSelected⟩, inMissing⟩
  have secondRestore : (second \ missing) ∪ removed = second := by
    apply reconstruct second (fun p included => (mem_inter.mp (mem_sdiff.mp (mem_inter.mp included).1).1).2)
    intro p inSecond inMissing
    have inFirst : p ∈ first := by
      by_contra absent
      exact rightActive p (mem_sdiff.mpr ⟨inSecond, absent⟩) inMissing
    have notSelected : p ∉ selected := fun included => selectedActive p included inMissing
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨inFirst, inSecond⟩, notSelected⟩, inMissing⟩
  have different : ¬(second \ missing = first \ missing ∧ head = ∅ ∧ selected = ∅) := by
    rintro ⟨same, emptyHead, emptySelected⟩
    apply nonprincipal
    exact ⟨by rw [← secondRestore, same, firstRestore], emptyHead, emptySelected⟩
  have strippedAdmissible : stripped ∈ switchedSpectrumPackets N radius := by
    change (head, first \ missing, second \ missing, selected) ∈ _
    exact mem_switchedSpectrumPackets.mpr
      ⟨headOk, keepDivisor _ firstOk, keepDivisor _ secondOk, chosenStripped, different⟩
  refine ⟨strippedAdmissible, sameLeft, sameRight, firstRestore, secondRestore, ?_⟩
  intro p included divides
  rcases mem_union.mp included with inFirst | inSecond
  · have eligible := mem_powerset.mp (mem_filter.mp firstOk).1 ((mem_sdiff.mp inFirst).1)
    exact (mem_sdiff.mp inFirst).2 (mem_filter.mpr ⟨eligible, divides⟩)
  · have eligible := mem_powerset.mp (mem_filter.mp secondOk).1 ((mem_sdiff.mp inSecond).1)
    exact (mem_sdiff.mp inSecond).2 (mem_filter.mpr ⟨eligible, divides⟩)

#print axioms sprintTailSwitched_stripMissing_spec

end

end UnifiedSievePilot
