import OrdinaryPrunedRosserProjection

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- The exact small-prime sieve retains only the head primes that do not divide N. -/
def ordinaryActiveHead (N : ℕ) : Finset ℕ := ordinaryHeadPrimes.filter (fun p => ¬p ∣ N)

/-- The physical quadratic Mangoldt arithmetic progression after pruning. -/
def ordinaryPrunedRawAP (N modulus : ℕ) (bases : Finset ℕ) : ℝ :=
  ∑ n ∈ ((range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ bases, ¬p ∣ n)).filter
    (fun n => modulus ∣ N - n), ordinaryMangoldtWeight N n

/-- The principal term of the reduced residue class N modulo the actual modulus. -/
def ordinaryAPPrincipal (N modulus : ℕ) : ℝ :=
  if N.Coprime modulus then ((N : ℝ) / 6) / (modulus.totient : ℝ) else 0

/-- The signed remainder of the actual pruned progression. -/
def ordinaryPrunedAPError (N modulus : ℕ) (bases : Finset ℕ) : ℝ :=
  ordinaryPrunedRawAP N modulus bases - ordinaryAPPrincipal N modulus

theorem ordinaryPrunedRawAP_eq_principal_add_error (N modulus : ℕ) (bases : Finset ℕ) :
    ordinaryPrunedRawAP N modulus bases = ordinaryAPPrincipal N modulus + ordinaryPrunedAPError N modulus bases := by
  unfold ordinaryPrunedAPError
  ring

theorem ordinaryPrunedRawAP_zero_of_not_coprime {N modulus : ℕ}
    (notCoprime : ¬N.Coprime modulus) (bases : Finset ℕ) : ordinaryPrunedRawAP N modulus bases = 0 := by
  unfold ordinaryPrunedRawAP
  apply sum_eq_zero
  intro n member
  obtain ⟨input, hits⟩ := mem_filter.mp member
  obtain ⟨before, coprime, _⟩ := mem_filter.mp input
  have dividesNumber := Nat.gcd_dvd_left N modulus
  have dividesDifference := (Nat.gcd_dvd_right N modulus).trans hits
  have dividesInput : N.gcd modulus ∣ n := by
    rw [← Nat.sub_sub_self (mem_range.mp before).le]
    exact Nat.dvd_sub dividesNumber dividesDifference
  have dividesOne := Nat.dvd_gcd dividesInput dividesNumber
  rw [coprime.gcd_eq_one] at dividesOne
  exact False.elim (notCoprime (Nat.dvd_one.mp dividesOne))

theorem ordinaryPrunedAPError_zero_of_not_coprime {N modulus : ℕ}
    (notCoprime : ¬N.Coprime modulus) (bases : Finset ℕ) : ordinaryPrunedAPError N modulus bases = 0 := by
  simp [ordinaryPrunedAPError, ordinaryAPPrincipal, notCoprime,
    ordinaryPrunedRawAP_zero_of_not_coprime notCoprime bases]

theorem ordinaryAP_prime_product_dvd {primes : Finset ℕ}
    (prime : ∀ p ∈ primes, p.Prime) (value : ℕ) :
    (∏ p ∈ primes, p) ∣ value ↔ ∀ p ∈ primes, p ∣ value := by
  constructor
  · intro divides p member
    exact (dvd_prod_of_mem id member).trans divides
  · induction primes using Finset.induction_on with
    | empty => simp
    | @insert p rest outside ih =>
      intro divides
      have pPrime := prime p (mem_insert_self _ _)
      have restPrime (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
      have coprime : p.Coprime (∏ q ∈ rest, q) :=
        Nat.coprime_prod_right_iff.mpr fun q member =>
          (Nat.coprime_primes pPrime (restPrime q member)).mpr (fun same => outside (same ▸ member))
      rw [prod_insert outside]
      exact coprime.mul_dvd_of_dvd_of_dvd (divides p (mem_insert_self _ _))
        (ih restPrime (fun q member => divides q (mem_insert_of_mem member)))

theorem ordinaryAP_Euler_expansion (primes : Finset ℕ) (density : ℕ → ℝ) :
    (∏ p ∈ primes, (1 - density p)) =
      ∑ subset ∈ primes.powerset, (-1 : ℝ)^subset.card * ∏ p ∈ subset, density p := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add]
  apply sum_congr rfl
  intro subset _
  have opposite (p : ℕ) : -density p = (-1 : ℝ) * density p := by ring
  simp_rw [opposite, prod_mul_distrib, prod_const]

private theorem ordinaryAP_indicator_product (primes : Finset ℕ)
    (prime : ∀ p ∈ primes, p.Prime) (value : ℕ) :
    (∏ p ∈ primes, if p ∣ value then (1 : ℝ) else 0) =
      if (∏ p ∈ primes, p) ∣ value then 1 else 0 := by
  by_cases divides : (∏ p ∈ primes, p) ∣ value
  · have condition := (ordinaryAP_prime_product_dvd prime value).mp divides
    simp only [divides, ite_true]
    exact (prod_congr rfl (g := fun _ => 1) (fun p member => ite_eq_left (condition p member))).trans (by simp)
  · rw [ite_eq_right divides]
    have witness : ¬∀ p ∈ primes, p ∣ value := (ordinaryAP_prime_product_dvd prime value).not.mp divides
    push Not at witness
    obtain ⟨p, member, misses⟩ := witness
    exact prod_eq_zero member (ite_eq_right misses)

theorem ordinaryActiveHead_prime {N p : ℕ} (member : p ∈ ordinaryActiveHead N) : p.Prime :=
  ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp member).1).2.2

theorem ordinaryActiveHead_coprime {N modulus : ℕ} {subset : Finset ℕ}
    (coprime : modulus.Coprime (∏ p ∈ ordinaryHeadPrimes, p))
    (included : subset ⊆ ordinaryActiveHead N) : modulus.Coprime (∏ p ∈ subset, p) :=
  coprime.coprime_dvd_right (prod_dvd_prod_of_subset _ _ _ (included.trans (filter_subset _ _)))

/-- Enforce the actual 3,5,7 sieve by signed inclusion-exclusion, with the
real mark/divisor multiplier retained in every arithmetic progression. -/
theorem ordinaryPrunedHeadColumn_eq_AP {N mark divisor : ℕ} (even : Even N) (bases : Finset ℕ)
    (markCoprime : mark.Coprime divisor)
    (headCoprime : (mark * divisor).Coprime (∏ p ∈ ordinaryHeadPrimes, p)) :
    ordinaryPrunedHeadColumn N mark divisor bases =
      ∑ subset ∈ (ordinaryActiveHead N).powerset,
        (-1 : ℝ)^subset.card * ordinaryPrunedRawAP N (mark * divisor * ∏ p ∈ subset, p) bases := by
  let inputs := (range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ bases, ¬p ∣ n)
  let head := ordinaryActiveHead N
  have marked (n : ℕ) : mark * divisor ∣ N - n ↔ mark ∣ N - n ∧ divisor ∣ N - n :=
    ⟨fun hits => ⟨(dvd_mul_right _ _).trans hits, (dvd_mul_left _ _).trans hits⟩,
      fun hits => markCoprime.mul_dvd_of_dvd_of_dvd hits.1 hits.2⟩
  have support : (range N).filter (fun n => n.Coprime N ∧ (∀ p ∈ bases, ¬p ∣ n) ∧
      mark ∣ N - n ∧ divisor ∣ N - n ∧ ∀ p ∈ ordinaryHeadPrimes, ¬p ∣ N → ¬p ∣ N - n) =
      inputs.filter (fun n => mark * divisor ∣ N - n ∧ ∀ p ∈ head, ¬p ∣ N - n) := by
    ext n
    simp only [inputs, head, ordinaryActiveHead, mem_filter, marked, and_imp]
    tauto
  rw [ordinaryPrunedHeadColumn_eq_active_head even, support, sum_filter]
  have column (subset : Finset ℕ) :
      ordinaryPrunedRawAP N (mark * divisor * ∏ p ∈ subset, p) bases =
        ∑ n ∈ inputs, if mark * divisor * (∏ p ∈ subset, p) ∣ N - n then ordinaryMangoldtWeight N n else 0 :=
    sum_filter ..
  simp_rw [column, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases hit : mark * divisor ∣ N - n
  · have each (subset : Finset ℕ) (member : subset ∈ head.powerset) :
        (if mark * divisor * (∏ p ∈ subset, p) ∣ N - n then ordinaryMangoldtWeight N n else 0) =
          ordinaryMangoldtWeight N n * ∏ p ∈ subset, if p ∣ N - n then (1 : ℝ) else 0 := by
      have included := mem_powerset.mp member
      have coprime := ordinaryActiveHead_coprime headCoprime included
      have equivalent : mark * divisor * (∏ p ∈ subset, p) ∣ N - n ↔ (∏ p ∈ subset, p) ∣ N - n :=
        ⟨fun d => (dvd_mul_left _ _).trans d, coprime.mul_dvd_of_dvd_of_dvd hit⟩
      rw [ordinaryAP_indicator_product subset (fun p member => ordinaryActiveHead_prime (included member)) (N - n)]
      by_cases d : (∏ p ∈ subset, p) ∣ N - n
      · simp [d, equivalent.mpr d]
      · simp [d, mt equivalent.mp d]
    rw [sum_congr rfl (fun subset member => by rw [each subset member])]
    simp_rw [mul_left_comm ((-1 : ℝ)^_)]
    rw [← mul_sum, ← ordinaryAP_Euler_expansion]
    by_cases avoids : ∀ p ∈ head, ¬p ∣ N - n
    · have factor : (∏ p ∈ head, (1 - if p ∣ N - n then (1 : ℝ) else 0)) = 1 := by
        refine (prod_congr rfl (g := fun _ => 1) (fun p member => ?_)).trans (by simp)
        rw [ite_eq_right (avoids p member), sub_zero]
      rw [ite_eq_left ⟨hit, avoids⟩, factor, mul_one]
    · simp only [hit, true_and, ite_eq_right avoids]
      push Not at avoids
      obtain ⟨p, member, divides⟩ := avoids
      rw [prod_eq_zero member (by simp [divides]), mul_zero]
  · have noDiv (subset : Finset ℕ) : ¬mark * divisor * (∏ p ∈ subset, p) ∣ N - n :=
      fun hits => hit ((dvd_mul_right _ _).trans hits)
    simp [hit, noDiv]

#print axioms ordinaryPrunedHeadColumn_eq_AP
#print axioms ordinaryPrunedAPError_zero_of_not_coprime

end

end UnifiedSievePilot
