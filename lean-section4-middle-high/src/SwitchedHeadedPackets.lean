import SwitchedPrincipalShortGate
import SwitchedHeadCharacters
import SwitchedPairCharacters

namespace UnifiedSievePilot

open Finset ChenSections.PrimitiveCharacters
open scoped Classical BigOperators

noncomputable section

/-- Join a head selection to the retained tail selection before projecting
onto the single primitive conductor. The principal part of the packet
depends on the short prime only. -/
theorem switchedHeadedPacket_eq_primitive {N radius short r s : ℕ}
    {head common selected exclusive : Finset ℕ}
    (headSubset : head ⊆ switchedActiveHead N) (selectedCommon : selected ⊆ common)
    (separate : Disjoint common exclusive)
    (eligible : common ∪ exclusive ⊆ switchedEligiblePrimes radius)
    (noMissing : ∀ p ∈ selected ∪ exclusive, p ∉ switchedMissingPrimes N radius)
    (rPrime : r.Prime) (sPrime : s.Prime) (rAbove : radius < r) (sAbove : radius < s)
    (ordered : short * r * s ≤ N) :
    let input := short * r * s
    let active := head ∪ (selected ∪ exclusive)
    Complex.ofReal
      ((switchedDivisorWeight head * ∏ p ∈ head, switchedCenteredFactor N input p) *
        (∏ p ∈ selected, switchedCommonActive N input radius p) *
        (∏ p ∈ common \ selected, switchedCommonPrincipal N input radius p) *
        ∏ p ∈ exclusive, switchedExclusiveActive N input radius p) =
      Complex.ofReal
        (switchedDivisorWeight head * (∏ p ∈ selected, (3 - (p : ℝ))) *
          (∏ p ∈ common \ selected, ((p : ℝ) - 2)) *
          switchedShortUnitGate N radius short (common \ selected)) *
        (-1 : ℂ) ^ active.card * ∑ χ ∈ primitiveFamily (∏ p ∈ active, p), star (χ N) * χ input := by
  intro input active
  have tailEligible : selected ∪ exclusive ⊆ switchedEligiblePrimes radius :=
    fun p member => eligible ((mem_union.mp member).elim
      (fun h => mem_union_left _ (selectedCommon h)) (mem_union_right _))
  have principalEligible : common \ selected ⊆ switchedEligiblePrimes radius :=
    fun p member => eligible (mem_union_left _ (mem_sdiff.mp member).1)
  have selectedProduct :
      (∏ p ∈ selected, switchedCommonActive N input radius p) =
        (∏ p ∈ selected, (3 - (p : ℝ))) *
          ∏ p ∈ selected, switchedCenteredFactor N input p := by
    rw [← Finset.prod_mul_distrib]
    exact prod_congr rfl fun p member => ite_eq_right (noMissing p (mem_union_left _ member))
  have exclusiveProduct :
      (∏ p ∈ exclusive, switchedExclusiveActive N input radius p) =
        ∏ p ∈ exclusive, switchedCenteredFactor N input p :=
    prod_congr rfl fun p member => ite_eq_right (noMissing p (mem_union_right _ member))
  have separateHead : Disjoint head (selected ∪ exclusive) :=
    switchedHead_tail_disjoint.mono headSubset tailEligible
  have centeredProduct :
      (∏ p ∈ head, switchedCenteredFactor N input p) *
      (∏ p ∈ selected, switchedCenteredFactor N input p) *
      (∏ p ∈ exclusive, switchedCenteredFactor N input p) =
        ∏ p ∈ active, switchedCenteredFactor N input p := by
    change _ = ∏ p ∈ head ∪ (selected ∪ exclusive), switchedCenteredFactor N input p
    rw [prod_union separateHead, prod_union (separate.mono_left selectedCommon)]
    ring
  have prime (p : ℕ) (member : p ∈ active) : p.Prime := by
    rcases mem_union.mp member with headMember | tailMember
    · exact ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp (headSubset headMember)).1).2.2
    · exact (switchedEligiblePrimes_spec (tailEligible tailMember)).2.2
  have unitN (p : ℕ) (member : p ∈ active) : ¬p ∣ N := by
    rcases mem_union.mp member with headMember | tailMember
    · exact (mem_filter.mp (headSubset headMember)).2
    · exact fun divides => noMissing p tailMember (mem_filter.mpr ⟨tailEligible tailMember, divides⟩)
  have principalProduct :
      (∏ p ∈ common \ selected, switchedCommonPrincipal N input radius p) =
        switchedShortUnitGate N radius short (common \ selected) *
          ∏ p ∈ common \ selected, ((p : ℝ) - 2) :=
    switchedCommonPrincipal_product_eq_short _ principalEligible rPrime sPrime rAbove sAbove
  rw [selectedProduct, exclusiveProduct, principalProduct]
  calc
    _ = Complex.ofReal
        (switchedDivisorWeight head * (∏ p ∈ selected, (3 - (p : ℝ))) *
          (∏ p ∈ common \ selected, ((p : ℝ) - 2)) *
          switchedShortUnitGate N radius short (common \ selected)) *
        Complex.ofReal (∏ p ∈ active, switchedCenteredFactor N input p) := by
      rw [← Complex.ofReal_mul, ← centeredProduct]
      congr 1
      ring
    _ = _ := by rw [switchedCenteredProduct_eq_primitive active ordered prime unitN]; ring

#print axioms switchedHeadedPacket_eq_primitive

end

end UnifiedSievePilot
