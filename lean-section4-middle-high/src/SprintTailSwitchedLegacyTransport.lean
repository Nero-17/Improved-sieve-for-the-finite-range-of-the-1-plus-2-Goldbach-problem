import SprintTailSwitchedLegacyStrippedValue

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised
open scoped Classical

noncomputable section

def sprintTailSwitchedLegacyBlock {N : ℕ} (lower : 90 ≤ log (N : ℝ))
    (head : Finset ℕ) (pair : UpperSwitchSelbergPair) : ℂ :=
  upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergNonprincipalCharacters head pair)
    (commonFrequencyLowPrimeValue lower pair.r)

def sprintTailSwitchedLegacyPart {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ)
    (family : ∀ head pair, Finset (UpperSwitchSelbergCharacters head pair)) : ℂ :=
  let missing := switchedMissingPrimes N radius
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  ((log (N : ℝ) / mass ^ 2 : ℝ) : ℂ) * ∑ pair ∈ sprintTailSwitchedRetainedPairs N radius,
    let first := ∏ p ∈ pair.1 \ missing, p
    let second := ∏ p ∈ pair.2 \ missing, p
    (switchedDivisorWeight (pair.1 ∩ missing) : ℂ) * ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
      ∑ selected ∈ (first.primeFactors ∩ second.primeFactors).powerset,
        let index : UpperSwitchSelbergPair := ⟨first, second, selected⟩
        upperSwitchSelbergSpectralBlockValue N head index (family head index) (commonFrequencyLowPrimeValue lower index.r)

def sprintTailSwitchedLegacySpectralPart {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ) : ℂ :=
  sprintTailSwitchedLegacyPart lower radius upperSwitchSelbergNonprincipalCharacters

/-- The actual retained spectral blocks cost exactly one virtual inverse
when they are enlarged to the historical low and high positive envelopes. -/
theorem sprintTailSwitched_legacySpectralPart_le {N radius : ℕ} (lower : 90 ≤ log (N : ℝ))
    (radiusBound : (radius : ℝ) ≤ upperSwitchSelbergLevel (log (N : ℝ))) :
    let length := log (N : ℝ)
    let missing := switchedMissingPrimes N radius
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    ‖sprintTailSwitchedLegacySpectralPart lower radius‖ ≤
      (length / mass ^ 2) * (switchedVirtualSurvivalProduct missing.toList)⁻¹ *
        ((∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
            ∑ pair ∈ upperSwitchSelbergLowPairs N length head, ‖sprintTailSwitchedLegacyBlock lower head pair‖) +
          ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
            ∑ pair ∈ upperSwitchSelbergHighPairs N length head, ‖sprintTailSwitchedLegacyBlock lower head pair‖) := by
  intro length missing mass
  let level := upperSwitchSelbergLevel length
  let indices := upperSwitchSelbergIndices N level
  let heads := upperSwitchSelbergHeadPrimes.powerset
  let target := indices ×ˢ indices
  let retained := sprintTailSwitchedRetainedPairs N radius
  let index (pair : Finset ℕ × Finset ℕ) : ℕ × ℕ := ((∏ p ∈ pair.1, p), ∏ p ∈ pair.2, p)
  let complexCost (pair : ℕ × ℕ) := ∑ head ∈ heads,
    ∑ selected ∈ (pair.1.primeFactors ∩ pair.2.primeFactors).powerset,
      sprintTailSwitchedLegacyBlock lower head ⟨pair.1, pair.2, selected⟩
  let cost (pair : ℕ × ℕ) := ∑ head ∈ heads,
    ∑ selected ∈ (pair.1.primeFactors ∩ pair.2.primeFactors).powerset,
      ‖sprintTailSwitchedLegacyBlock lower head ⟨pair.1, pair.2, selected⟩‖
  let fromOriginal (pair : Finset ℕ × Finset ℕ) := index (pair.1 \ missing, pair.2 \ missing)
  have positiveCost (pair : ℕ × ℕ) : 0 ≤ cost pair := by unfold cost; positivity
  have normCost (pair : ℕ × ℕ) : ‖complexCost pair‖ ≤ cost pair := by
    unfold complexCost cost
    exact (norm_sum_le _ _).trans (sum_le_sum (fun head _ => norm_sum_le _ _))
  have unique (left right : Finset ℕ × Finset ℕ) (leftEligible : left.1 ∪ left.2 ⊆ switchedEligiblePrimes radius)
      (rightEligible : right.1 ∪ right.2 ⊆ switchedEligiblePrimes radius) (equal : index left = index right) :
      left = right := by
    have prime (points : Finset ℕ) (included : points ⊆ switchedEligiblePrimes radius) :
        (∏ p ∈ points, p).primeFactors = points :=
      Nat.primeFactors_prod (fun _ member => (switchedEligiblePrimes_spec (included member)).2.2)
    have first := congrArg (Nat.primeFactors ∘ Prod.fst) equal
    have second := congrArg (Nat.primeFactors ∘ Prod.snd) equal
    change (∏ p ∈ left.1, p).primeFactors = (∏ p ∈ right.1, p).primeFactors at first
    change (∏ p ∈ left.2, p).primeFactors = (∏ p ∈ right.2, p).primeFactors at second
    rw [prime left.1 (fun _ h => leftEligible (mem_union_left _ h)),
      prime right.1 (fun _ h => rightEligible (mem_union_left _ h))] at first
    rw [prime left.2 (fun _ h => leftEligible (mem_union_right _ h)),
      prime right.2 (fun _ h => rightEligible (mem_union_right _ h))] at second
    exact Prod.ext first second
  have included (pair : Finset ℕ × Finset ℕ) (member : pair ∈ retained) : fromOriginal pair ∈ target := by
    obtain ⟨firstMember, secondMember⟩ := mem_product.mp (mem_filter.mp member).1
    obtain ⟨firstIndex, firstCoprime⟩ := sprintTailSwitched_strippedIndex (N := N) firstMember
    obtain ⟨secondIndex, secondCoprime⟩ := sprintTailSwitched_strippedIndex (N := N) secondMember
    exact mem_product.mpr ⟨mem_upperSwitchSelbergIndices.mpr
      (sprintTailSwitched_oldIndex radiusBound firstIndex firstCoprime).1,
      mem_upperSwitchSelbergIndices.mpr (sprintTailSwitched_oldIndex radiusBound secondIndex secondCoprime).1⟩
  have removedNonneg (pair : Finset ℕ × Finset ℕ) : 0 ≤ switchedDivisorWeight (pair.1 ∩ missing) := by
    unfold switchedDivisorWeight
    apply prod_nonneg
    intro p member
    have eligible := (mem_filter.mp (mem_inter.mp member).2).1
    have lowerNat := (switchedEligiblePrimes_spec eligible).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ p by omega)))
  have spectrumBound :
      ‖∑ pair ∈ retained, (switchedDivisorWeight (pair.1 ∩ missing) : ℂ) * complexCost (fromOriginal pair)‖ ≤
        (switchedVirtualSurvivalProduct missing.toList)⁻¹ * ∑ pair ∈ target, cost pair := by
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum (fun pair _ => ?_)).trans
      (sprintTailSwitched_pairEnvelope_transport N radius target index unique included cost
        (fun pair _ => positiveCost pair))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (removedNonneg pair)]
    exact mul_le_mul_of_nonneg_left (normCost (fromOriginal pair)) (removedNonneg pair)
  have reorganize : (∑ pair ∈ target, cost pair) =
      (∑ head ∈ heads, ∑ pair ∈ upperSwitchSelbergLowPairs N length head, ‖sprintTailSwitchedLegacyBlock lower head pair‖) +
        ∑ head ∈ heads, ∑ pair ∈ upperSwitchSelbergHighPairs N length head, ‖sprintTailSwitchedLegacyBlock lower head pair‖ := by
    unfold cost
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro head _
    rw [sum_product, ← upperSwitchSelbergPairs_sum N level (fun pair => ‖sprintTailSwitchedLegacyBlock lower head pair‖)]
    unfold upperSwitchSelbergLowPairs upperSwitchSelbergHighPairs level
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have scalarNonneg : 0 ≤ length / mass ^ 2 := div_nonneg (by dsimp [length]; linarith only [lower]) (sq_nonneg _)
  change ‖((length / mass ^ 2 : ℝ) : ℂ) * ∑ pair ∈ retained,
    (switchedDivisorWeight (pair.1 ∩ missing) : ℂ) * complexCost (fromOriginal pair)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg scalarNonneg]
  exact (mul_le_mul_of_nonneg_left spectrumBound scalarNonneg).trans_eq (by rw [reorganize]; ring)

#print axioms sprintTailSwitched_legacySpectralPart_le

end

end UnifiedSievePilot
