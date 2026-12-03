import SwitchedPairPackets
import SwitchedCharacterProjection

namespace UnifiedSievePilot

open Finset DirichletCharacter ChenSections.PrimitiveCharacters
open scoped Classical BigOperators

noncomputable section

def switchedPacketCharacterValue (N input radius : ℕ) (common exclusive selected : Finset ℕ) : ℂ :=
  let active := selected ∪ exclusive
  if ∀ p ∈ active, p ∉ switchedMissingPrimes N radius then
    (∏ p ∈ selected, (3 - (p : ℂ))) *
      (∏ p ∈ common \ selected, (switchedCommonPrincipal N input radius p : ℂ)) *
      (-1 : ℂ) ^ active.card *
      ∑ χ ∈ primitiveFamily (∏ p ∈ active, p), star (χ N) * χ input
  else 0

theorem switchedPacket_eq_characters {N input radius : ℕ}
    {common exclusive selected : Finset ℕ}
    (separate : Disjoint common exclusive) (selectedCommon : selected ⊆ common)
    (eligible : common ∪ exclusive ⊆ switchedEligiblePrimes radius) (ordered : input ≤ N) :
    (((∏ p ∈ selected, switchedCommonActive N input radius p) *
      (∏ p ∈ common \ selected, switchedCommonPrincipal N input radius p) *
      ∏ p ∈ exclusive, switchedExclusiveActive N input radius p : ℝ) : ℂ) =
      switchedPacketCharacterValue N input radius common exclusive selected := by
  let active := selected ∪ exclusive
  have within : active ⊆ switchedEligiblePrimes radius := fun p member =>
    eligible (mem_union.mpr ((mem_union.mp member).imp (fun h => selectedCommon h) id))
  by_cases noMissing : ∀ p ∈ selected ∪ exclusive, p ∉ switchedMissingPrimes N radius
  · have prime (p : ℕ) (member : p ∈ active) : p.Prime :=
      (switchedEligiblePrimes_spec (within member)).2.2
    have unitN (p : ℕ) (member : p ∈ active) : ¬p ∣ N :=
      fun divides => noMissing p member (mem_filter.mpr ⟨within member, divides⟩)
    have selectedExpansion :
        (∏ p ∈ selected, switchedCommonActive N input radius p) =
          (∏ p ∈ selected, (3 - (p : ℝ))) *
            ∏ p ∈ selected, switchedCenteredFactor N input p := by
      rw [← Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro p member
      exact ite_eq_right (noMissing p (mem_union_left _ member))
    have exclusiveExpansion :
        (∏ p ∈ exclusive, switchedExclusiveActive N input radius p) =
          ∏ p ∈ exclusive, switchedCenteredFactor N input p := by
      apply prod_congr rfl
      intro p member
      exact ite_eq_right (noMissing p (mem_union_right _ member))
    rw [selectedExpansion, exclusiveExpansion]
    have combine :
        (∏ p ∈ selected, switchedCenteredFactor N input p) *
          (∏ p ∈ exclusive, switchedCenteredFactor N input p) =
        ∏ p ∈ active, switchedCenteredFactor N input p :=
      (prod_union (separate.mono_left selectedCommon)).symm
    have castWeights : Complex.ofReal (∏ p ∈ selected, (3 - (p : ℝ))) =
        ∏ p ∈ selected, (3 - (p : ℂ)) := by
      rw [Complex.ofReal_prod]
      simp only [Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    have castPrincipal : Complex.ofReal (∏ p ∈ common \ selected, switchedCommonPrincipal N input radius p) =
        ∏ p ∈ common \ selected, (switchedCommonPrincipal N input radius p : ℂ) :=
      Complex.ofReal_prod _ _
    simp only [switchedPacketCharacterValue, ite_eq_left noMissing, Complex.ofReal_mul,
      castWeights, castPrincipal]
    calc
      _ =
        (∏ p ∈ selected, (3 - (p : ℂ))) *
          (∏ p ∈ common \ selected, (switchedCommonPrincipal N input radius p : ℂ)) *
          (((∏ p ∈ selected, switchedCenteredFactor N input p) *
            (∏ p ∈ exclusive, switchedCenteredFactor N input p) : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul]
              ring
      _ = _ := by
        rw [combine, switchedCenteredProduct_eq_primitive active ordered prime unitN]
        ring
  · simp only [switchedPacketCharacterValue, ite_eq_right noMissing]
    push_neg at noMissing
    obtain ⟨p, member, missing⟩ := noMissing
    rcases mem_union.mp member with selectedMember | exclusiveMember
    · rw [prod_eq_zero selectedMember (by simp [switchedCommonActive, missing]),
        zero_mul, zero_mul, Complex.ofReal_zero]
    · rw [prod_eq_zero exclusiveMember (by simp [switchedExclusiveActive, missing]),
        mul_zero, Complex.ofReal_zero]

/-- Exact primitive-character expansion of a physical switched pair. -/
theorem switchedPairProduct_eq_primitiveSum {N input radius : ℕ} (first second : Finset ℕ)
    (eligible : first ∪ second ⊆ switchedEligiblePrimes radius) (ordered : input ≤ N) :
    let common := first ∩ second
    let exclusive := (first \ second) ∪ (second \ first)
    (switchedPairProduct N input radius first second : ℂ) =
      ∑ selected ∈ common.powerset, switchedPacketCharacterValue N input radius common exclusive selected := by
  intro common exclusive
  rw [switchedPairProduct_eq_packets N input radius first second eligible, Complex.ofReal_sum]
  apply sum_congr rfl
  intro selected member
  apply switchedPacket_eq_characters _ (mem_powerset.mp member) _ ordered
  · rw [Finset.disjoint_left]
    intro p both oneSide
    obtain ⟨left, right⟩ := mem_inter.mp both
    rcases mem_union.mp oneSide with h | h
    · exact (mem_sdiff.mp h).2 right
    · exact (mem_sdiff.mp h).2 left
  · intro p member
    apply eligible
    rcases mem_union.mp member with both | oneSide
    · exact mem_union_left _ (mem_inter.mp both).1
    · rcases mem_union.mp oneSide with left | right
      · exact mem_union_left _ (mem_sdiff.mp left).1
      · exact mem_union_right _ (mem_sdiff.mp right).1

#print axioms switchedPacket_eq_characters
#print axioms switchedPairProduct_eq_primitiveSum

end

end UnifiedSievePilot
