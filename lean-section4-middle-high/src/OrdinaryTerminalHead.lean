import OrdinaryTerminalArithmetic
import OrdinaryTerminalRestore

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private def terminalFourHead : Finset ℕ := {3, 5, 7, 11}

private theorem terminalFourHead_mem (p : ℕ) :
    p ∈ terminalFourHead ↔ p.Prime ∧ 2 < p ∧ p ≤ 11 := by
  by_cases small : p ≤ 11
  · interval_cases p <;> decide +kernel
  · have outside : p ∉ terminalFourHead := by
      simp only [terminalFourHead, mem_insert, mem_singleton]
      omega
    simp [small, outside]

def terminalActiveHead (N : ℕ) : Finset ℕ :=
  terminalFourHead.filter (fun p => ¬p ∣ N)

private theorem activeHead_classification {N p : ℕ} (member : p ∈ terminalActiveHead N) :
    p.Prime ∧ 2 < p ∧ p ≤ 11 ∧ ¬p ∣ N := by
  obtain ⟨head, divisor⟩ := mem_filter.mp member
  exact ⟨((terminalFourHead_mem p).mp head).1,
    ((terminalFourHead_mem p).mp head).2.1,
    ((terminalFourHead_mem p).mp head).2.2, divisor⟩

private theorem activeHead_eq_sieve {N : ℕ}
    (headBelow : (11 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ))) :
    (sievePrimes N).filter (· ≤ 11) = terminalActiveHead N := by
  ext p
  simp only [sievePrimes, terminalActiveHead, mem_filter, mem_range, terminalFourHead_mem]
  constructor
  · rintro ⟨⟨_, prime, above, notDvd⟩, below⟩
    exact ⟨⟨prime, above, below⟩, notDvd⟩
  · rintro ⟨⟨prime, above, below⟩, notDvd⟩
    have cutoff : (p : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) :=
      (show (p : ℝ) ≤ 11 by exact_mod_cast below).trans headBelow
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor cutoff), prime, above, notDvd⟩, below⟩

private theorem distinct_prime_product_dvd {primes : Finset ℕ}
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
      have restPrime (q : ℕ) (hq : q ∈ rest) := prime q (mem_insert_of_mem hq)
      have coprime : p.Coprime (∏ q ∈ rest, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes pPrime (restPrime q hq)).mpr (fun same => outside (same ▸ hq))
      rw [prod_insert outside]
      exact coprime.mul_dvd_of_dvd_of_dvd (divides p (mem_insert_self _ _))
        (ih restPrime (fun q hq => divides q (mem_insert_of_mem hq)))

private theorem terminalHeadSubset_square_coprime {N q : ℕ} (qPrime : q.Prime) (qAbove : 11 < q)
    (primes : Finset ℕ) (sub : primes ⊆ terminalActiveHead N) :
    (q * q).Coprime (∏ p ∈ primes, p) := by
  have one : q.Coprime (∏ p ∈ primes, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p member
    have properties := activeHead_classification (sub member)
    exact (Nat.coprime_primes qPrime properties.1).mpr (by have := properties.2.2.1; omega)
  exact Nat.coprime_mul_iff_left.mpr ⟨one, one⟩

private theorem terminalEulerExpansion (primes : Finset ℕ) (density : ℕ → ℝ) :
    (∏ p ∈ primes, (1 - density p)) =
      ∑ subset ∈ primes.powerset, (-1 : ℝ)^subset.card * ∏ p ∈ subset, density p := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add]
  apply sum_congr rfl
  intro subset _
  have opposite (p : ℕ) : -density p = (-1 : ℝ) * density p := by ring
  simp_rw [opposite, prod_mul_distrib, prod_const]

private theorem terminalIndicatorProduct (primes : Finset ℕ)
    (prime : ∀ p ∈ primes, p.Prime) (value : ℕ) :
    (∏ p ∈ primes, if p ∣ value then (1 : ℝ) else 0) =
      if (∏ p ∈ primes, p) ∣ value then 1 else 0 := by
  by_cases dividing : (∏ p ∈ primes, p) ∣ value
  · have condition := (distinct_prime_product_dvd prime value).mp dividing
    simp only [dividing, ite_true]
    simpa only [prod_const_one] using
      (prod_congr (f := fun p => if p ∣ value then (1 : ℝ) else 0) (g := fun _ => 1) rfl
        (fun p member => ite_eq_left (condition p member)))
  · rw [ite_eq_right dividing]
    have witness : ¬ ∀ p ∈ primes, p ∣ value := (distinct_prime_product_dvd prime value).not.mp dividing
    push Not at witness
    obtain ⟨p, pMember, missing⟩ := witness
    exact prod_eq_zero pMember (ite_eq_right missing)

def terminalRawProgression (N modulus : ℕ) : ℝ :=
  ∑ n ∈ (range N).filter (fun n => n.Coprime N ∧ modulus ∣ N - n), ordinaryMangoldtWeight N n

private def terminalHeadProgression (N q : ℕ) : ℝ :=
  ∑ n ∈ (range N).filter (fun n => n.Coprime N ∧ q*q ∣ N - n ∧
    ∀ p ∈ terminalActiveHead N, ¬p ∣ N - n), ordinaryMangoldtWeight N n

private theorem actualSquareProgression_le_head {N q : ℕ}
    (headBelow : (11 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ))) :
    actualSquareProgression N q ≤ terminalHeadProgression N q := by
  have subset :
      (siftedPrimeInputs N).filter (fun n => q * q ∣ N - n) ⊆
        (range N).filter (fun n => n.Coprime N ∧ q*q ∣ N-n ∧
          ∀ p ∈ terminalActiveHead N, ¬p ∣ N-n) := by
    intro n member
    obtain ⟨hinput, square⟩ := mem_filter.mp member
    obtain ⟨below, _, coprime, complement, survives⟩ := mem_filter.mp hinput
    refine mem_filter.mpr ⟨below, coprime, square, fun p head divides => ?_⟩
    have properties := activeHead_classification head
    have factor : p ∈ (N - n).primeFactors := Nat.mem_primeFactors.mpr ⟨properties.1, divides, by omega⟩
    have headBound : (p : ℝ) ≤ 11 := by exact_mod_cast properties.2.2.1
    exact (not_lt_of_ge (headBound.trans headBelow)) (survives p factor)
  have identity :
      actualSquareProgression N q =
        ∑ n ∈ (siftedPrimeInputs N).filter (fun n => q*q ∣ N-n), ordinaryMangoldtWeight N n := by
    unfold actualSquareProgression
    apply sum_congr rfl
    intro n member
    have prime := (mem_filter.mp (mem_filter.mp member).1).2.1
    simp [quadraticPrimeWeight, ordinaryMangoldtWeight, ArithmeticFunction.vonMangoldt_apply_prime prime]
  rw [identity, terminalHeadProgression]
  exact sum_le_sum_of_subset_of_nonneg subset (fun n member _ =>
    ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp member).1))

private theorem terminalHeadProgression_expansion {N q : ℕ} (qPrime : q.Prime) (qAbove : 11 < q) :
    terminalHeadProgression N q =
      ∑ subset ∈ (terminalActiveHead N).powerset,
        (-1 : ℝ)^subset.card * terminalRawProgression N (q*q * ∏ p ∈ subset, p) := by
  let inputs := (range N).filter (fun n => n.Coprime N)
  let head := terminalActiveHead N
  have column (subset : Finset ℕ) :
      terminalRawProgression N (q*q * ∏ p ∈ subset, p) =
        ∑ n ∈ inputs, if q*q * (∏ p ∈ subset, p) ∣ N-n then ordinaryMangoldtWeight N n else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [terminalRawProgression, inputs, mem_filter]
    tauto
  have support :
      (range N).filter (fun n => n.Coprime N ∧ q*q ∣ N-n ∧ ∀ p ∈ head, ¬p ∣ N-n) =
        inputs.filter (fun n => q*q ∣ N-n ∧ ∀ p ∈ head, ¬p ∣ N-n) := by
    ext n; simp [inputs, and_assoc]
  unfold terminalHeadProgression
  rw [support, sum_filter]
  simp_rw [column, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n nMember
  by_cases square : q*q ∣ N-n
  · have subsetIte (subset : Finset ℕ) (member : subset ∈ head.powerset) :
        (if q*q * (∏ p ∈ subset, p) ∣ N-n then ordinaryMangoldtWeight N n else 0) =
          ordinaryMangoldtWeight N n * ∏ p ∈ subset, if p ∣ N-n then (1 : ℝ) else 0 := by
      have inHead := mem_powerset.mp member
      have coprime := terminalHeadSubset_square_coprime qPrime qAbove subset inHead
      have iff' : q*q * (∏ p ∈ subset, p) ∣ N-n ↔ (∏ p ∈ subset, p) ∣ N-n := by
        exact ⟨fun d => (dvd_mul_left _ _).trans d, coprime.mul_dvd_of_dvd_of_dvd square⟩
      rw [terminalIndicatorProduct subset (fun p h => (activeHead_classification (inHead h)).1) (N-n)]
      by_cases divisor : (∏ p ∈ subset, p) ∣ N - n
      · simp [divisor, iff'.mpr divisor]
      · simp [divisor, mt iff'.mp divisor]
    rw [sum_congr rfl (fun subset member => by rw [subsetIte subset member])]
    simp_rw [mul_left_comm ((-1 : ℝ)^_)]
    rw [← mul_sum, ← terminalEulerExpansion]
    by_cases avoids : ∀ p ∈ head, ¬p ∣ N-n
    · have productOne : (∏ p ∈ terminalActiveHead N, (1 - if p ∣ N-n then (1 : ℝ) else 0)) = 1 := by
        refine (prod_congr rfl (g := fun _ => 1) (fun p member => ?_)).trans (by simp)
        rw [ite_eq_right (avoids p member), sub_zero]
      rw [ite_eq_left ⟨square, avoids⟩, productOne, mul_one]
    · simp only [square, true_and, ite_eq_right avoids]
      have witness := avoids
      push Not at witness
      obtain ⟨p, member, divides⟩ := witness
      rw [prod_eq_zero member (by simp [divides]), mul_zero]
  · have noDiv (subset : Finset ℕ) : ¬ q*q * (∏ p ∈ subset, p) ∣ N-n :=
      fun h => square ((dvd_mul_right _ _).trans h)
    simp [square, noDiv]

private theorem terminalPrimeProduct_totient {primes : Finset ℕ}
    (prime : ∀ p ∈ primes, p.Prime) :
    (((∏ p ∈ primes, p).totient : ℕ) : ℝ) = ∏ p ∈ primes, ((p : ℝ) - 1) := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p rest outside ih =>
    have pPrime := prime p (mem_insert_self _ _)
    have restPrime (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
    have coprime : p.Coprime (∏ q ∈ rest, q) := by
      exact Nat.coprime_prod_right_iff.mpr fun q member =>
        (Nat.coprime_primes pPrime (restPrime q member)).mpr (fun same => outside (same ▸ member))
    rw [prod_insert outside, Nat.totient_mul coprime, Nat.totient_prime pPrime,
      Nat.cast_mul, Nat.cast_sub pPrime.one_le, Nat.cast_one, prod_insert outside, ih restPrime]

private theorem terminalSquareTotient {q : ℕ} (prime : q.Prime) :
    ((q * q).totient : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
  rw [← pow_two, show q ^ (2 : ℕ) = q ^ (1 + 1) by rfl,
    Nat.totient_prime_pow_succ prime, pow_one, Nat.cast_mul, Nat.cast_sub prime.one_le, Nat.cast_one]

private theorem terminalHeadPrincipal_expansion {N q : ℕ} (qPrime : q.Prime) (qAbove : 11 < q)
    (headBelow : (11 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ))) :
    (∑ subset ∈ (terminalActiveHead N).powerset,
      (-1 : ℝ)^subset.card * (((N : ℝ) / 6) / ((q*q * ∏ p ∈ subset, p).totient : ℝ))) =
        ((N : ℝ) / 6) * terminalSquareHeadVolume N * (1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
  unfold terminalSquareHeadVolume
  rw [activeHead_eq_sieve headBelow]
  change _ = ((N : ℝ) / 6) *
    (terminalActiveHead N).prod (fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ) - 1)) *
      (1 / ((q : ℝ) * ((q : ℝ) - 1)))
  rw [terminalEulerExpansion, mul_sum, sum_mul]
  apply sum_congr rfl
  intro subset member
  have inside := mem_powerset.mp member
  have coprime := terminalHeadSubset_square_coprime qPrime qAbove subset inside
  rw [Nat.totient_mul coprime, Nat.cast_mul, terminalSquareTotient qPrime,
    terminalPrimeProduct_totient (fun p h => (activeHead_classification (inside h)).1)]
  simp only [one_div, ← prod_inv_distrib, div_eq_mul_inv, mul_inv_rev]
  ring

theorem terminalActiveHead_subset_coprime {N q : ℕ} (qPrime : q.Prime) (qNotDvd : ¬q ∣ N)
    (subset : Finset ℕ) (member : subset ∈ (terminalActiveHead N).powerset) :
    (q * q * ∏ p ∈ subset, p).Coprime N := by
  have qCoprime := qPrime.coprime_iff_not_dvd.mpr qNotDvd
  refine Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨qCoprime, qCoprime⟩, ?_⟩
  apply Nat.coprime_prod_left_iff.mpr
  intro p pMember
  have properties := activeHead_classification ((mem_powerset.mp member) pMember)
  exact properties.1.coprime_iff_not_dvd.mpr properties.2.2.2

theorem terminalActiveHead_subset_odd {N q : ℕ} (qPrime : q.Prime) (qAbove : 11 < q)
    (subset : Finset ℕ) (member : subset ∈ (terminalActiveHead N).powerset) :
    Odd (q * q * ∏ p ∈ subset, p) := by
  have oddQ := qPrime.odd_of_ne_two (by omega)
  have allOdd : ∀ p ∈ subset, Odd p := by
    intro p pMember
    have properties := activeHead_classification ((mem_powerset.mp member) pMember)
    exact properties.1.odd_of_ne_two (by have := properties.2.1; omega)
  have oddProduct (primes : Finset ℕ) (h : ∀ p ∈ primes, Odd p) : Odd (∏ p ∈ primes, p) := by
    induction primes using Finset.induction_on with
    | empty => simp
    | @insert p rest missing ih =>
      rw [prod_insert missing]
      exact (h p (mem_insert_self _ _)).mul (ih fun t tMember => h t (mem_insert_of_mem tMember))
  exact (oddQ.mul oddQ).mul (oddProduct subset allOdd)

theorem terminalActiveHead_subset_modulus_le {N q : ℕ}
    (subset : Finset ℕ) (member : subset ∈ (terminalActiveHead N).powerset) :
    q * q * (∏ p ∈ subset, p) ≤ q * q * 1155 := by
  apply Nat.mul_le_mul_left
  have contained : subset ⊆ terminalFourHead := (mem_powerset.mp member).trans (filter_subset _ _)
  have product : (∏ p ∈ subset, p) ∣ ∏ p ∈ terminalFourHead, p := prod_dvd_prod_of_subset _ _ _ contained
  have check : (∏ p ∈ terminalFourHead, p) = 1155 := by decide +kernel
  rw [check] at product
  exact Nat.le_of_dvd (by decide) product

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The actual small square column requires only reduced-residue estimates
at the 16 possible moduli q²d with d dividing 1155. -/
theorem terminalSquareColumn_le_from_residues {N q : ℕ}
    (qPrime : q.Prime) (qAbove : 11 < q) (headBelow : (11 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (estimates : ¬q ∣ N → ∀ subset ∈ (terminalActiveHead N).powerset,
      |terminalRawProgression N (q * q * ∏ p ∈ subset, p) -
        ((N : ℝ) / 6) / ((q * q * ∏ p ∈ subset, p).totient : ℝ)| ≤ 8 * sqrt (N : ℝ)) :
    actualSquareProgression N q ≤
      ((N : ℝ) / 6) * terminalSquareHeadVolume N * (1 / ((q : ℝ) * ((q : ℝ) - 1))) +
        128 * sqrt (N : ℝ) := by
  by_cases qDiv : q ∣ N
  · rw [actualSquareProgression_zero_of_dvd qPrime qDiv]
    have headNonneg : 0 ≤ terminalSquareHeadVolume N := by
      unfold terminalSquareHeadVolume
      rw [activeHead_eq_sieve headBelow]
      apply prod_nonneg
      intro p member
      have pLarge : (2 : ℝ) < p := by exact_mod_cast (activeHead_classification member).2.1
      change 0 ≤ 1 - 1 / ((p : ℝ) - 1)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have qReal : (11 : ℝ) < q := by exact_mod_cast qAbove
    have qOne : 0 < (q : ℝ) - 1 := by linarith
    positivity
  · refine (actualSquareProgression_le_head headBelow).trans ?_
    have headCount : (terminalActiveHead N).powerset.card ≤ 16 := by
      rw [card_powerset]
      have count := card_le_card (filter_subset (fun p => ¬p ∣ N) terminalFourHead)
      have agreed : terminalFourHead.card = 4 := by decide +kernel
      rw [agreed] at count
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) count).trans_eq (by decide)
    have fee :
        (∑ subset ∈ (terminalActiveHead N).powerset,
          (-1 : ℝ)^subset.card * (terminalRawProgression N (q*q * ∏ p ∈ subset, p) -
            ((N : ℝ) / 6) / ((q*q * ∏ p ∈ subset, p).totient : ℝ))) ≤ 128 * sqrt (N : ℝ) := by
      calc
        _ ≤ ∑ _d ∈ (terminalActiveHead N).powerset, 8 * sqrt (N : ℝ) := by
          apply sum_le_sum
          intro subset member
          have signed (value : ℝ) : (-1 : ℝ)^subset.card * value ≤ |value| := by
            refine (le_abs_self _).trans_eq ?_
            rw [abs_mul, abs_pow]
            norm_num
          exact (signed _).trans (estimates qDiv subset member)
        _ = ((terminalActiveHead N).powerset.card : ℝ) * (8 * sqrt (N : ℝ)) := by simp
        _ ≤ _ := (mul_le_mul_of_nonneg_right (show ((terminalActiveHead N).powerset.card : ℝ) ≤ 16 by
          exact_mod_cast headCount) (by positivity)).trans_eq (by ring)
    simp only [mul_sub, sum_sub_distrib] at fee
    rw [← terminalHeadProgression_expansion qPrime qAbove,
      terminalHeadPrincipal_expansion qPrime qAbove headBelow] at fee
    linarith only [fee]

#print axioms terminalRawProgression
#print axioms terminalHeadProgression_expansion
#print axioms terminalSquareColumn_le_from_residues

end
end UnifiedSievePilot
