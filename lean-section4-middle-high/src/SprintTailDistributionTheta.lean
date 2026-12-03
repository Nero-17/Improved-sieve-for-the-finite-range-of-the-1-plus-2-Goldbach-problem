import SprintCentralOrdinaryTheta

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

/-- The physical predecessor subsets inherit the verified global
Chebyshev estimate. -/
theorem tail_predecessor_theta_upper [GeneralizedRiemannHypothesis] (primes : Finset ℕ)
    (allPrime : ∀ p ∈ primes, p.Prime) {x : ℝ} (xNonnegative : 0 ≤ x) :
    (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ x), log (p : ℝ)) ≤ 1.25506 * x := by
  have sumInTheta : (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ x), log (p : ℝ)) ≤
      Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨present, below⟩ := mem_filter.mp hp
      have prime := allPrime p present
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff xNonnegative).mpr below⟩, prime⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  exact sumInTheta.trans ((centralOrdinary_theta_bound xNonnegative).trans
    (mul_le_mul_of_nonneg_right (by norm_num) xNonnegative))

#print axioms tail_predecessor_theta_upper

end UnifiedSievePilot
