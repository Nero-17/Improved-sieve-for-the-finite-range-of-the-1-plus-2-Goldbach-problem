import SprintTailSwitchedMassTransport

namespace UnifiedSievePilot

open Finset

/-- Removing virtually missing factors preserves the physical level and
leaves only primes coprime to the number being sifted. -/
theorem sprintTailSwitched_strippedIndex {N radius : ℕ} {divisor : Finset ℕ}
    (indexed : divisor ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius) :
    let stripped := divisor \ switchedMissingPrimes N radius
    stripped ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius ∧
      ∀ p ∈ stripped, ¬p ∣ N := by
  intro stripped
  obtain ⟨inside, level⟩ := mem_filter.mp indexed
  have included := mem_powerset.mp inside
  have strippedSubset : stripped ⊆ divisor := sdiff_subset
  have strippedBound : (∏ p ∈ stripped, p) ≤ ∏ p ∈ divisor, p :=
    prod_le_prod_of_subset_of_one_le strippedSubset (fun p member _ =>
      (switchedEligiblePrimes_spec (included member)).2.2.pos)
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (strippedSubset.trans included), strippedBound.trans level⟩, ?_⟩
  intro p member divides
  exact (mem_sdiff.mp member).2 (mem_filter.mpr ⟨included (strippedSubset member), divides⟩)

/-- The product of an actual stripped divisor is an admissible historical
Selberg index at any larger level, with exactly the same prime support. -/
theorem sprintTailSwitched_oldIndex {N radius : ℕ} {level : ℝ} {divisor : Finset ℕ}
    (larger : (radius : ℝ) ≤ level)
    (indexed : divisor ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (coprime : ∀ p ∈ divisor, ¬ p ∣ N) :
    let index := ∏ p ∈ divisor, p
    (1 ≤ index ∧ (index : ℝ) ≤ level ∧ Squarefree index ∧ index.Coprime (210 * N)) ∧
      index.primeFactors = divisor := by
  intro index
  have support (p : ℕ) (member : p ∈ divisor) : 11 ≤ p ∧ p.Prime := by
    have eligible := (mem_powerset.mp (mem_filter.mp indexed).1) member
    exact ⟨(switchedEligiblePrimes_spec eligible).1, (switchedEligiblePrimes_spec eligible).2.2⟩
  have indexPositive : 0 < index := prod_pos (fun p member => (support p member).2.pos)
  have indexBound : (index : ℝ) ≤ level :=
    (Nat.cast_le.mpr (mem_filter.mp indexed).2).trans larger
  have indexSquarefree : Squarefree index := ChenSections.SharedWindows.squarefree_prime_product divisor
    (fun p member => (support p member).2)
  have indexCoprime : index.Coprime (210 * N) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p member
    have prime := (support p member).2
    have below (k : ℕ) (positive : 0 < k) (small : k < 11) : p.Coprime k :=
      prime.coprime_iff_not_dvd.mpr (fun factor => (not_le_of_gt (small.trans_le (support p member).1))
        (Nat.le_of_dvd positive factor))
    have smallCoprime : p.Coprime 210 :=
      Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_mul_iff_right.mpr ⟨below 2 (by decide) (by decide), below 3 (by decide) (by decide)⟩,
          below 5 (by decide) (by decide)⟩, below 7 (by decide) (by decide)⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨smallCoprime, prime.coprime_iff_not_dvd.mpr (coprime p member)⟩
  exact ⟨⟨indexPositive, indexBound, indexSquarefree, indexCoprime⟩,
    Nat.primeFactors_prod (fun p member => (support p member).2)⟩

#print axioms sprintTailSwitched_oldIndex

end UnifiedSievePilot
