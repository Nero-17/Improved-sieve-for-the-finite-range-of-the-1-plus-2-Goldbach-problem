import SprintOrdinaryAPHead

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- Reduced-residue density of the specified residue N, including zero
when the actual coprimality filter excludes that residue. -/
def ordinaryAPDensity (N modulus : ℕ) : ℝ :=
  if N.Coprime modulus then 1 / (modulus.totient : ℝ) else 0

theorem ordinaryAPPrincipal_eq_density (N modulus : ℕ) :
    ordinaryAPPrincipal N modulus = ((N : ℝ) / 6) * ordinaryAPDensity N modulus := by
  unfold ordinaryAPPrincipal ordinaryAPDensity
  split <;> ring

@[simp] theorem ordinaryAPDensity_one (N : ℕ) : ordinaryAPDensity N 1 = 1 := by
  simp [ordinaryAPDensity]

theorem ordinaryAPDensity_prime (N : ℕ) {p : ℕ} (prime : p.Prime) (odd : 2 < p) :
    ordinaryAPDensity N p = ordinaryLocalDensity N p := by
  have equivalence : N.Coprime p ↔ ¬p ∣ N :=
    ⟨fun h => prime.coprime_iff_not_dvd.mp h.symm,
      fun h => (prime.coprime_iff_not_dvd.mpr h).symm⟩
  simp [ordinaryAPDensity, equivalence, Nat.totient_prime prime, Nat.cast_sub prime.one_le,
    ordinaryLocalDensity, odd, rootPrimeDensity]

theorem ordinaryAPDensity_mul {N left right : ℕ} (coprime : left.Coprime right) :
    ordinaryAPDensity N (left * right) = ordinaryAPDensity N left * ordinaryAPDensity N right := by
  unfold ordinaryAPDensity
  by_cases leftCoprime : N.Coprime left
  · by_cases rightCoprime : N.Coprime right
    · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨leftCoprime, rightCoprime⟩),
        if_pos leftCoprime, if_pos rightCoprime, Nat.totient_mul coprime, Nat.cast_mul]
      simp only [one_div, mul_inv_rev, mul_comm]
    · rw [if_neg (fun both => rightCoprime (Nat.coprime_mul_iff_right.mp both).2),
        if_neg rightCoprime, mul_zero]
  · rw [if_neg (fun both => leftCoprime (Nat.coprime_mul_iff_right.mp both).1),
      if_neg leftCoprime, zero_mul]

theorem ordinaryAPDensity_prime_product (N : ℕ) (primes : Finset ℕ)
    (prime : ∀ p ∈ primes, p.Prime) (odd : ∀ p ∈ primes, 2 < p) :
    ordinaryAPDensity N (∏ p ∈ primes, p) = ∏ p ∈ primes, ordinaryLocalDensity N p := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p rest outside ih =>
    have pPrime := prime p (mem_insert_self _ _)
    have restPrime (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
    have coprime : p.Coprime (∏ q ∈ rest, q) :=
      Nat.coprime_prod_right_iff.mpr fun q member =>
        (Nat.coprime_primes pPrime (restPrime q member)).mpr (fun same => outside (same ▸ member))
    rw [prod_insert outside, ordinaryAPDensity_mul coprime,
      ordinaryAPDensity_prime N pPrime (odd p (mem_insert_self _ _)),
      ih restPrime (fun q member => odd q (mem_insert_of_mem member)), prod_insert outside]

theorem ordinaryAPHeadVolume_eq_active (N : ℕ) : ordinaryHeadVolume N =
    ∏ p ∈ ordinaryActiveHead N, (1 - ordinaryLocalDensity N p) := by
  unfold ordinaryHeadVolume
  rw [density_product_eq_filter N ordinaryHeadPrimes (fun p member =>
    ((mem_ordinaryHeadPrimes_iff p).mp member).1)]
  change (∏ p ∈ ordinaryActiveHead N, (1 - rootPrimeDensity p)) = _
  apply prod_congr rfl
  intro p member
  have head := mem_filter.mp member
  have odd := ((mem_ordinaryHeadPrimes_iff p).mp head.1).1
  simp [ordinaryLocalDensity, odd, head.2]

theorem ordinaryAPHeadPrincipal_eq {N modulus : ℕ}
    (headCoprime : modulus.Coprime (∏ p ∈ ordinaryHeadPrimes, p)) :
    (∑ subset ∈ (ordinaryActiveHead N).powerset,
      (-1 : ℝ)^subset.card * ordinaryAPPrincipal N (modulus * ∏ p ∈ subset, p)) =
      ordinaryAPPrincipal N modulus * ordinaryHeadVolume N := by
  rw [ordinaryAPHeadVolume_eq_active, ordinaryAP_Euler_expansion, mul_sum]
  apply sum_congr rfl
  intro subset member
  have included := mem_powerset.mp member
  have coprime := ordinaryActiveHead_coprime headCoprime included
  rw [ordinaryAPPrincipal_eq_density, ordinaryAPDensity_mul coprime,
    ordinaryAPDensity_prime_product N subset (fun p present => ordinaryActiveHead_prime (included present))
      (fun p present => ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp (included present)).1).1),
    ordinaryAPPrincipal_eq_density]
  ring

/-- The signed arithmetic-progression error after the exact three-prime head. -/
def ordinaryHeadAPError (N modulus : ℕ) (bases : Finset ℕ) : ℝ :=
  ∑ subset ∈ (ordinaryActiveHead N).powerset,
    (-1 : ℝ)^subset.card * ordinaryPrunedAPError N (modulus * ∏ p ∈ subset, p) bases

/-- The density and exact signed error of a true pruned head progression. -/
theorem ordinaryPrunedHeadColumn_eq_principal_APError {N mark divisor : ℕ} (even : Even N)
    (bases : Finset ℕ) (markCoprime : mark.Coprime divisor)
    (headCoprime : (mark * divisor).Coprime (∏ p ∈ ordinaryHeadPrimes, p)) :
    ordinaryPrunedHeadColumn N mark divisor bases =
      ordinaryAPPrincipal N (mark * divisor) * ordinaryHeadVolume N +
        ordinaryHeadAPError N (mark * divisor) bases := by
  rw [ordinaryPrunedHeadColumn_eq_AP even bases markCoprime headCoprime]
  simp_rw [ordinaryPrunedRawAP_eq_principal_add_error, mul_add]
  rw [sum_add_distrib, ordinaryAPHeadPrincipal_eq headCoprime]
  rfl

#print axioms ordinaryPrunedHeadColumn_eq_principal_APError
#print axioms ordinaryAPDensity_prime_product

end

end UnifiedSievePilot
