import SprintTailSwitchedOldIndex
import ChenSections.MiddleRevisedCentralSelbergDecomposition

namespace UnifiedSievePilot

open Finset ChenSections.MiddleRevised ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

private theorem sprintTailSwitched_head_eq_old (N input : ℕ) :
    switchedHeadIndicator N (N - input) = upperSwitchSelbergHeadIndicator N input := by
  unfold switchedHeadIndicator upperSwitchSelbergHeadIndicator upperSwitchSelbergHeadPrimes
  by_cases survives : ∀ p ∈ ({3, 5, 7} : Finset ℕ), ¬p ∣ N → ¬p ∣ N - input
  · rw [ite_eq_left survives]
    symm
    apply prod_eq_one
    intro p member
    obtain ⟨head, active⟩ := mem_filter.mp member
    exact ite_eq_right (survives p head active)
  · rw [ite_eq_right survives]
    push Not at survives
    obtain ⟨p, head, active, divides⟩ := survives
    exact (prod_eq_zero (f := fun p : ℕ => if p ∣ N - input then (0 : ℝ) else 1)
      (mem_filter.mpr ⟨head, active⟩) (ite_eq_left divides)).symm

private theorem sprintTailSwitched_oldBlock_expanded (N input : ℕ)
    (head : Finset ℕ) (pair : UpperSwitchSelbergPair) :
    upperSwitchSelbergSpectralBlock N input head pair (upperSwitchSelbergCharacterFamily head pair) =
      (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHeadWeight N head : ℝ) : ℂ) *
        upperSwitchSelbergHeadAverage (commonFrequencyHeadModulus head) (N : ℤ) (input : ℤ) *
        pair.primitiveTerm N input := by
  unfold upperSwitchSelbergSpectralBlock upperSwitchSelbergCharacterFamily upperSwitchSelbergSpectralPhase
    upperSwitchSelbergHeadAverage UpperSwitchSelbergPair.primitiveTerm
  simp only [sum_product, upperSwitchSelbergGluedCharacter_apply, Int.cast_natCast, star_mul]
  simp_rw [div_eq_mul_inv, mul_sum, sum_mul]
  simp_rw [mul_sum, sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro ξ _
  apply sum_congr rfl
  intro χ _
  ring

/-- Re-expand a stripped physical pair using the exact historical head
mixture, so that the low/high conductor cut uses the historical head modulus. -/
theorem sprintTailSwitched_strippedPair_eq_oldHead {N input radius : ℕ} {level : ℝ}
    (first second : Finset ℕ) (larger : (radius : ℝ) ≤ level)
    (ordered : input ≤ N) (headUnit : input.Coprime 105)
    (firstIndexed : first ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (secondIndexed : second ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (firstCoprime : ∀ p ∈ first, ¬p ∣ N) (secondCoprime : ∀ p ∈ second, ¬p ∣ N) :
    let firstIndex := ∏ p ∈ first, p
    let secondIndex := ∏ p ∈ second, p
    Complex.ofReal (switchedHeadIndicator N (N - input) *
      (switchedDivisorWeight first * switchedDivisorWeight second * switchedPairProduct N input radius first second)) =
      ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ selected ∈ (first ∩ second).powerset,
        upperSwitchSelbergSpectralBlock N input head ⟨firstIndex, secondIndex, selected⟩
          (upperSwitchSelbergCharacterFamily head ⟨firstIndex, secondIndex, selected⟩) := by
  intro firstIndex secondIndex
  obtain ⟨firstFact, firstSupport⟩ := sprintTailSwitched_oldIndex larger firstIndexed firstCoprime
  obtain ⟨secondFact, secondSupport⟩ := sprintTailSwitched_oldIndex larger secondIndexed secondCoprime
  have fromPhysical : switchedPairProduct N input radius first second =
      ∏ p ∈ first ∪ second, (if p ∈ first then upperSwitchSelbergB N input p else 1) *
        (if p ∈ second then upperSwitchSelbergB N input p else 1) := by
    unfold switchedPairProduct
    apply prod_congr rfl
    intro p member
    have notMissing : p ∉ switchedMissingPrimes N radius := fun missing =>
      (mem_union.mp member).elim (fun inFirst => firstCoprime p inFirst (mem_filter.mp missing).2)
        (fun inSecond => secondCoprime p inSecond (mem_filter.mp missing).2)
    simp only [ite_eq_right notMissing, switchedPairedExponent, pow_add, pow_ite, pow_one, pow_zero,
      switchedCenteredFactor, upperSwitchSelbergB]
  have oldExpansion := UpperSwitchSelbergPair.pairProduct_eq_primitiveTerms
    (mem_upperSwitchSelbergIndices.mpr firstFact) (mem_upperSwitchSelbergIndices.mpr secondFact) ordered
  change firstIndex.primeFactors = first at firstSupport
  change secondIndex.primeFactors = second at secondSupport
  have pairEq : Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second *
      switchedPairProduct N input radius first second) =
      ∑ selected ∈ (first ∩ second).powerset, (UpperSwitchSelbergPair.mk firstIndex secondIndex selected).primitiveTerm N input := by
    unfold upperSwitchSelbergWeight at oldExpansion
    rw [firstSupport, secondSupport] at oldExpansion
    rw [fromPhysical]
    exact oldExpansion
  rw [Complex.ofReal_mul, sprintTailSwitched_head_eq_old, upperSwitchSelbergHeadIndicator_eq_headAverages ordered headUnit,
    pairEq, sum_mul]
  apply sum_congr rfl
  intro head _
  rw [mul_sum]
  apply sum_congr rfl
  intro selected _
  exact (sprintTailSwitched_oldBlock_expanded N input head ⟨firstIndex, secondIndex, selected⟩).symm

#print axioms sprintTailSwitched_strippedPair_eq_oldHead

end

end UnifiedSievePilot
