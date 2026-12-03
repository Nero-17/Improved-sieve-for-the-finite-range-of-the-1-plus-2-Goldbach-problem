import SprintTailDistributionLogWeights
import SprintTailDistributionSubsetMass
import Mathlib.Algebra.Order.Field.Basic

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

noncomputable section

private theorem tail_even_products_reciprocal_rank_sum (primes : Finset ℕ) (minPairs : ℕ) :
    (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) ≤
      ∑ rank ∈ range (primes.card + 1), ∑ block ∈ primes.powersetCard (2 * (rank + minPairs)),
        ∏ p ∈ block, (p : ℝ)⁻¹ := by
  let family := (range (primes.card + 1)).sigma (fun rank => primes.powersetCard (2 * (rank + minPairs)))
  let tag : Finset ℕ → (Σ _ : ℕ, Finset ℕ) := fun block => ⟨block.card / 2 - minPairs, block⟩
  have included : (tailEvenProducts primes minPairs).image tag ⊆ family := by
    intro cell member
    obtain ⟨block, blockMember, rfl⟩ := mem_image.mp member
    obtain ⟨powerset, lower, even⟩ := mem_filter.mp blockMember
    have subset := mem_powerset.mp powerset
    have upper := card_le_card subset
    apply mem_sigma.mpr
    exact ⟨mem_range.mpr (by dsimp [tag]; omega), mem_powersetCard.mpr ⟨subset, by dsimp [tag]; omega⟩⟩
  have injective : Set.InjOn tag (tailEvenProducts primes minPairs : Set (Finset ℕ)) := by
    intro a _ b _ equal
    exact congrArg (fun cell : Σ _ : ℕ, Finset ℕ => cell.2) equal
  have compare : (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) ≤
      ∑ cell ∈ family, 1 / (∏ p ∈ cell.2, (p : ℝ)) := by
    exact sum_le_sum_of_injOn tag injective included (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  simpa only [family, sum_sigma, one_div, ← prod_inv_distrib] using compare

/-- The filtered even residual family of rank at least four is bounded by
the generating series, with each physical squarefree residual counted once. -/
theorem tail_even_products_reciprocal_le_cosh (primes : Finset ℕ) :
    (∑ block ∈ tailEvenProducts primes, 1 / (∏ p ∈ block, (p : ℝ))) ≤
      cosh (∑ p ∈ primes, 1 / (p : ℝ)) - 1 - (∑ p ∈ primes, 1 / (p : ℝ)) ^ 2 / 2 := by
  apply (tail_even_products_reciprocal_rank_sum primes 2).trans
  simp only [one_div]
  exact tail_even_subset_rank_sum_le_cosh primes (fun p => (p : ℝ)⁻¹) (fun _ _ => by positivity) (primes.card + 1)

#print axioms tail_even_products_reciprocal_le_cosh

/-- The version for the large last-prime range, retaining even ranks from two. -/
theorem tail_even_two_products_reciprocal_le_cosh (primes : Finset ℕ) :
    (∑ block ∈ tailEvenProducts primes 1, 1 / (∏ p ∈ block, (p : ℝ))) ≤
      cosh (∑ p ∈ primes, 1 / (p : ℝ)) - 1 := by
  apply (tail_even_products_reciprocal_rank_sum primes 1).trans
  simp only [one_div]
  let total := ∑ p ∈ primes, (p : ℝ)⁻¹
  have tail := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh total)
  have truncation := tail.summable.sum_le_tsum (range (primes.card + 1)) (fun rank _ =>
    show 0 ≤ total ^ (2 * (rank + 1)) / ((2 * (rank + 1)).factorial : ℝ) by positivity)
  rw [tail.tsum_eq] at truncation
  norm_num [sum_range_succ, Nat.factorial] at truncation
  exact (sum_le_sum (fun rank _ => tail_subset_rank_mass_le primes (fun p => (p : ℝ)⁻¹)
    (fun _ _ => by positivity) (2 * (rank + 1)))).trans (by simpa only [total, sum_range_succ] using truncation)

#print axioms tail_even_two_products_reciprocal_le_cosh

/-- Count the part above the ninth-tenths split by its logarithmic weight.
The smaller products can be counted by the injective natural product map. -/
theorem tail_odd_products_large_count_upper (primes : Finset ℕ) {cutoff constant : ℝ} {minPairs : ℕ}
    (cutoffLarge : 1 < cutoff) (primePositive : ∀ p ∈ primes, 1 ≤ p)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ constant * threshold) :
    (((tailOddProducts primes cutoff minPairs).filter (fun block : Finset ℕ =>
      cutoff ^ (9 / 10 : ℝ) < ∏ p ∈ block, (p : ℝ))).card : ℝ) ≤
      constant * cutoff * (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) /
        ((9 / 10) * log cutoff) := by
  let large := (tailOddProducts primes cutoff minPairs).filter fun block : Finset ℕ =>
    cutoff ^ (9 / 10 : ℝ) < ∏ p ∈ block, (p : ℝ)
  have cutoffPositive : 0 < cutoff := zero_lt_one.trans cutoffLarge
  have logPositive : 0 < log cutoff := log_pos cutoffLarge
  have nonnegative (block : Finset ℕ) (member : block ∈ tailOddProducts primes cutoff minPairs) :
      0 ≤ log (∏ p ∈ block, (p : ℝ)) := by
    have included := mem_powerset.mp (mem_filter.mp member).1
    have allFactors : ∀ p ∈ block, (1 : ℝ) ≤ p := fun p actual => by
      exact_mod_cast primePositive p (included actual)
    have productBound : ∀ support : Finset ℕ, (∀ p ∈ support, (1 : ℝ) ≤ p) →
        1 ≤ ∏ p ∈ support, (p : ℝ) := by
      intro support
      induction support using Finset.induction_on with
      | empty => simp
      | @insert p rest absent ih =>
        intro factors
        have pLower := factors p (mem_insert_self _ _)
        have restLower := ih (fun q present => factors q (mem_insert_of_mem present))
        rw [prod_insert absent]
        nlinarith only [mul_nonneg (sub_nonneg.mpr pLower) (sub_nonneg.mpr restLower), pLower, restLower]
    exact log_nonneg (productBound _ allFactors)
  apply (le_div_iff₀ (mul_pos (by norm_num) logPositive)).mpr
  change (large.card : ℝ) * ((9 / 10) * log cutoff) ≤ _
  calc
    _ = ∑ block ∈ large, (9 / 10) * log cutoff := by simp [nsmul_eq_mul]
    _ ≤ ∑ block ∈ large, log (∏ p ∈ block, (p : ℝ)) := by
      apply sum_le_sum
      intro block member
      have productLower := (mem_filter.mp member).2
      have comparison := log_le_log (rpow_pos_of_pos cutoffPositive (9 / 10 : ℝ)) productLower.le
      rw [log_rpow cutoffPositive] at comparison
      simpa only [mul_comm] using comparison
    _ ≤ ∑ block ∈ tailOddProducts primes cutoff minPairs, log (∏ p ∈ block, (p : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun block member _ => nonnegative block member)
    _ ≤ _ := tail_odd_product_log_sum_upper primes primePositive cutoffPositive.le theta

#print axioms tail_odd_products_large_count_upper

end
end UnifiedSievePilot
