import RowAssembly

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

noncomputable section

/-- Removal of divisors of N only increases the sieve product. -/
theorem sprintTailBase_volume_from_closedProduct {N : ℕ} {volumeConstant : ℝ}
    (lengthPositive : 0 < log (N : ℝ))
    (closedLower : volumeConstant ≤ (3 / 32) * log (N : ℝ) *
      (∏ p ∈ (Icc 3 ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))) :
    ((N : ℝ) / 6) * (volumeConstant / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  let allPrimes := (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime
  let factor (p : ℕ) := (1 : ℝ) - 1 / ((p : ℝ) - 1)
  have included : sievePrimes N ⊆ allPrimes := by
    intro p member
    obtain ⟨within, prime, greater, _⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨greater, Nat.le_of_lt_succ (mem_range.mp within)⟩, prime⟩
  have prodBound : (∏ p ∈ allPrimes, factor p) ≤ ∏ p ∈ sievePrimes N, factor p := by
    refine prod_le_prod_of_subset_of_le_one₀ included ?_ ?_
    · intro p member
      have atLeastThree : 3 ≤ p := (mem_Icc.mp (mem_filter.mp member).1).1
      have greater : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
      unfold factor
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · intro p member _
      have atLeastThree : 3 ≤ p := (mem_Icc.mp (mem_filter.mp member).1).1
      have greater : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
      unfold factor
      exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
  have scalar : volumeConstant / ((3 / 32) * log (N : ℝ)) ≤ ∏ p ∈ allPrimes, factor p := by
    apply (div_le_iff₀ (by positivity)).mpr
    change volumeConstant ≤ (∏ p ∈ allPrimes, factor p) * ((3 / 32) * log (N : ℝ))
    rw [mul_comm]
    exact closedLower
  unfold sieveScale
  exact mul_le_mul_of_nonneg_left (scalar.trans prodBound) (by positivity)

#print axioms sprintTailBase_volume_from_closedProduct

end

end UnifiedSievePilot
