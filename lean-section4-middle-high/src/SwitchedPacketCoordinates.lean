import SwitchedHeadedPackets
import ChenSections.SharedWindowsPrimeProduct

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

/-- The four coordinates used by the spectrum certificate are the exact
products of the principal overlap, selected overlap and the two differences. -/
theorem switchedPacket_products {N radius : ℕ} {first second selected head : Finset ℕ}
    (firstAdmissible : first ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (secondAdmissible : second ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (selection : selected ⊆ first ∩ second) (headAdmissible : head ⊆ switchedActiveHead N) :
    let principal := (first ∩ second) \ selected
    let exclusiveFirst := first \ second
    let exclusiveSecond := second \ first
    let active := head ∪ (selected ∪ (exclusiveFirst ∪ exclusiveSecond))
    let principalProduct := ∏ p ∈ principal, p
    let selectedProduct := ∏ p ∈ selected, p
    let firstProduct := ∏ p ∈ exclusiveFirst, p
    let secondProduct := ∏ p ∈ exclusiveSecond, p
    principalProduct * selectedProduct * firstProduct ≤ radius ∧
      principalProduct * selectedProduct * secondProduct ≤ radius ∧
      (∏ p ∈ active, p) = (∏ p ∈ head, p) * selectedProduct * firstProduct * secondProduct ∧
      Squarefree principalProduct ∧ Squarefree selectedProduct ∧
      Squarefree firstProduct ∧ Squarefree secondProduct := by
  intro principal exclusiveFirst exclusiveSecond active principalProduct selectedProduct firstProduct secondProduct
  obtain ⟨firstSubset, firstUpper⟩ := mem_filter.mp firstAdmissible
  obtain ⟨secondSubset, secondUpper⟩ := mem_filter.mp secondAdmissible
  have unionEligible : first ∪ second ⊆ switchedEligiblePrimes radius := fun p member =>
    (mem_union.mp member).elim ((mem_powerset.mp firstSubset) ·) ((mem_powerset.mp secondSubset) ·)
  have firstSplit : (first ∩ second) ∪ exclusiveFirst = first := by
    ext p
    by_cases firstMember : p ∈ first <;> by_cases secondMember : p ∈ second <;>
      simp [exclusiveFirst, firstMember, secondMember]
  have secondSplit : (first ∩ second) ∪ exclusiveSecond = second := by
    ext p
    by_cases firstMember : p ∈ first <;> by_cases secondMember : p ∈ second <;>
      simp [exclusiveSecond, firstMember, secondMember]
  have disFirst : Disjoint (first ∩ second) exclusiveFirst :=
    Finset.disjoint_left.mpr fun p inBoth inFirst => (mem_sdiff.mp inFirst).2 (mem_inter.mp inBoth).2
  have disSecond : Disjoint (first ∩ second) exclusiveSecond :=
    Finset.disjoint_left.mpr fun p inBoth inSecond => (mem_sdiff.mp inSecond).2 (mem_inter.mp inBoth).1
  have disExclusive : Disjoint exclusiveFirst exclusiveSecond :=
    Finset.disjoint_left.mpr fun p inFirst inSecond => (mem_sdiff.mp inFirst).2 (mem_sdiff.mp inSecond).1
  have disActive := (Finset.disjoint_union_right.mpr ⟨disFirst, disSecond⟩).mono_left selection
  have commonSplit : principal ∪ selected = first ∩ second := sdiff_union_of_subset selection
  have disCommon : Disjoint principal selected :=
    Finset.disjoint_left.mpr fun p inactive chosen => (mem_sdiff.mp inactive).2 chosen
  have firstProductMatch : principalProduct * selectedProduct * firstProduct = ∏ p ∈ first, p := by
    rw [← firstSplit, prod_union disFirst, ← commonSplit, prod_union disCommon]
  have secondProductMatch : principalProduct * selectedProduct * secondProduct = ∏ p ∈ second, p := by
    rw [← secondSplit, prod_union disSecond, ← commonSplit, prod_union disCommon]
  have tailSubset : selected ∪ (exclusiveFirst ∪ exclusiveSecond) ⊆ switchedEligiblePrimes radius := by
    intro p member
    apply unionEligible
    rcases mem_union.mp member with chosen | side
    · exact mem_union_left _ (mem_inter.mp (selection chosen)).1
    · rcases mem_union.mp side with firstOnly | secondOnly
      · exact mem_union_left _ (mem_sdiff.mp firstOnly).1
      · exact mem_union_right _ (mem_sdiff.mp secondOnly).1
  have headDisjoint : Disjoint head (selected ∪ (exclusiveFirst ∪ exclusiveSecond)) :=
    switchedHead_tail_disjoint.mono headAdmissible tailSubset
  have exactActive :
      (∏ p ∈ active, p) = (∏ p ∈ head, p) * selectedProduct * firstProduct * secondProduct := by
    change (∏ p ∈ head ∪ (selected ∪ (exclusiveFirst ∪ exclusiveSecond)), p) = _
    rw [prod_union headDisjoint, prod_union disActive, prod_union disExclusive]
    change (∏ p ∈ head, p) * (selectedProduct * (firstProduct * secondProduct)) = _
    ac_rfl
  have prime {p : ℕ} (member : p ∈ first ∪ second) : p.Prime :=
    (switchedEligiblePrimes_spec (unionEligible member)).2.2
  refine ⟨?_, ?_, exactActive, ?_, ?_, ?_, ?_⟩
  · rwa [firstProductMatch]
  · rwa [secondProductMatch]
  · exact ChenSections.SharedWindows.squarefree_prime_product principal
      (fun p member => prime (mem_union_left _ (mem_inter.mp (mem_sdiff.mp member).1).1))
  · exact ChenSections.SharedWindows.squarefree_prime_product selected
      (fun p member => prime (mem_union_left _ (mem_inter.mp (selection member)).1))
  · exact ChenSections.SharedWindows.squarefree_prime_product exclusiveFirst
      (fun p member => prime (mem_union_left _ (mem_sdiff.mp member).1))
  · exact ChenSections.SharedWindows.squarefree_prime_product exclusiveSecond
      (fun p member => prime (mem_union_right _ (mem_sdiff.mp member).1))

#print axioms switchedPacket_products

end

end UnifiedSievePilot
