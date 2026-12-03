import SwitchedScoreProjection

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

private def actualOrderedTriples (N n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let factors := (N - n).primeFactors
  if Squarefree (N - n) ∧ factors.card = 3 ∧
      ∀ p ∈ factors, exp ((3 / 32) * log (N : ℝ)) < (p : ℝ) then
    (factors.product (factors.product factors)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  else ∅

def switchedOrderedSummand (N radius q r s : ℕ) : ℝ :=
  let length := log (N : ℝ)
  let complement := N - q * r * s
  quadraticPrimeWeight N complement *
    ((1 - revisedUpperLongWeight length q / 3) * revisedUpperLongWeight length r *
      revisedUpperLongWeight length s *
      (switchedHeadIndicator N complement * switchedPhysicalSquare N radius q r s)) / 4

def switchedAmbientTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let primes := (range N).filter Nat.Prime
  ((primes.product (primes.product primes)).filter fun t =>
    t.1 * t.2.1 * t.2.2 < N ∧
      exp ((3 / 32 : ℝ) * log (N : ℝ)) < (t.1 : ℝ) ∧
      exp ((3 / 32 : ℝ) * log (N : ℝ)) < (t.2.1 : ℝ) ∧
      exp ((3 / 32 : ℝ) * log (N : ℝ)) < (t.2.2 : ℝ))

private theorem actualOrderedTriples_supported {N n : ℕ} {t : ℕ × ℕ × ℕ}
    (member : t ∈ actualOrderedTriples N n) :
    t.1 * t.2.1 * t.2.2 = N - n ∧ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      exp ((3 / 32 : ℝ) * log (N : ℝ)) < (t.1 : ℝ) ∧
      exp ((3 / 32 : ℝ) * log (N : ℝ)) < (t.2.1 : ℝ) ∧
      exp ((3 / 32 : ℝ) * log (N : ℝ)) < (t.2.2 : ℝ) := by
  rcases t with ⟨q, r, s⟩
  unfold actualOrderedTriples at member
  dsimp only at member
  split_ifs at member with good
  · obtain ⟨squarefree, count, sifted⟩ := good
    obtain ⟨inProduct, qneR, qneS, rneS⟩ := mem_filter.mp member
    obtain ⟨qMember, other⟩ := mem_product.mp inProduct
    obtain ⟨rMember, sMember⟩ := mem_product.mp other
    have same : ({q, r, s} : Finset ℕ) = (N - n).primeFactors := by
      apply eq_of_subset_of_card_le
      · intro p inTriple
        simp only [mem_insert, mem_singleton] at inTriple
        rcases inTriple with rfl | rfl | rfl <;> assumption
      · rw [count]
        simp [qneR, qneS, rneS]
    have product : q * r * s = N - n := by
      rw [← Nat.prod_primeFactors_of_squarefree squarefree, ← same]
      simp [qneR, qneS, rneS, mul_assoc]
    exact ⟨product, Nat.prime_of_mem_primeFactors qMember, Nat.prime_of_mem_primeFactors rMember,
      Nat.prime_of_mem_primeFactors sMember, sifted q qMember, sifted r rMember, sifted s sMember⟩
  · exact False.elim (notMem_empty _ member)

theorem switchedPhysicalSquare_nonnegative (N radius q r s : ℕ) :
    0 ≤ switchedPhysicalSquare N radius q r s := by
  have large : ∀ p ∈ (switchedMissingPrimes N radius).toList, 2 < p := by
    intro p member
    have eligible := (mem_filter.mp (Finset.mem_toList.mp member)).1
    exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1
  unfold switchedPhysicalSquare
  exact div_nonneg (switchedVirtualAverage_nonneg _ _ large (fun _ => sq_nonneg _) ∅)
    (switchedVirtualSurvivalProduct_pos _ large).le

private theorem switchedOrderedSummand_nonnegative {N radius q r s : ℕ} (positive : 0 < N) :
    0 ≤ switchedOrderedSummand N radius q r s := by
  have realPositive : (0 : ℝ) < N := by exact_mod_cast positive
  have ratio : ((N - q * r * s : ℕ) : ℝ) / N ≤ 1 :=
    (div_le_one realPositive).mpr (by exact_mod_cast Nat.sub_le N (q * r * s))
  have logarithm : 0 ≤ log ((N - q * r * s : ℕ) : ℝ) := by
    by_cases zero : N - q * r * s = 0
    · simp [zero]
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  have weight : 0 ≤ quadraticPrimeWeight N (N - q * r * s) := by
    exact mul_nonneg (mul_nonneg logarithm (by positivity)) (sub_nonneg.mpr ratio)
  have head : 0 ≤ switchedHeadIndicator N (N - q * r * s) := by
    unfold switchedHeadIndicator
    split <;> norm_num
  unfold switchedOrderedSummand
  exact div_nonneg (mul_nonneg weight (mul_nonneg (mul_nonneg (mul_nonneg
    (by linarith [revisedUpperLongWeight_le_one (log (N : ℝ)) q])
    (revisedUpperLongWeight_nonneg (log (N : ℝ)) r))
    (revisedUpperLongWeight_nonneg (log (N : ℝ)) s))
    (mul_nonneg head (switchedPhysicalSquare_nonnegative N radius q r s)))) (by norm_num)

private theorem actualOrderedTriples_sum (N radius n : ℕ) (nWithin : n < N) :
    quadraticPrimeWeight N n * switchedPhysicalTripleCharge N radius n =
      ∑ t ∈ actualOrderedTriples N n, switchedOrderedSummand N radius t.1 t.2.1 t.2.2 := by
  classical
  unfold switchedPhysicalTripleCharge
  dsimp only
  by_cases good : Squarefree (N - n) ∧ (N - n).primeFactors.card = 3 ∧
      ∀ q ∈ (N - n).primeFactors, exp ((3 / 32) * log (N : ℝ)) < (q : ℝ)
  · rw [ite_eq_left good]
    have support := show actualOrderedTriples N n =
        (((N - n).primeFactors.product ((N - n).primeFactors.product (N - n).primeFactors)).filter
          (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) by
      unfold actualOrderedTriples
      exact ite_eq_left good
    have flatten (f : ℕ × ℕ × ℕ → ℝ) :
        (∑ t ∈ (N - n).primeFactors.product ((N - n).primeFactors.product (N - n).primeFactors), f t) =
          ∑ q ∈ (N - n).primeFactors, ∑ r ∈ (N - n).primeFactors, ∑ s ∈ (N - n).primeFactors, f (q, r, s) := by
      calc
        _ = ∑ q ∈ (N - n).primeFactors, ∑ t ∈ (N - n).primeFactors.product (N - n).primeFactors,
          f (q, t) := Finset.sum_product ..
        _ = _ := sum_congr rfl (fun q _ => Finset.sum_product ..)
    rw [support, sum_filter, flatten, ← mul_div_assoc]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro q qMember
    apply sum_congr rfl
    intro r rMember
    apply sum_congr rfl
    intro s sMember
    by_cases distinct : q ≠ r ∧ q ≠ s ∧ r ≠ s
    · have tripleMember : (q, r, s) ∈ actualOrderedTriples N n := by
        rw [support]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨qMember, mem_product.mpr ⟨rMember, sMember⟩⟩, distinct⟩
      have product := (actualOrderedTriples_supported tripleMember).1
      change q * r * s = N - n at product
      have complement : N - q * r * s = n := by omega
      simp [distinct, switchedOrderedSummand, complement]
    · simp [distinct]
  · rw [ite_eq_right good]
    unfold actualOrderedTriples
    dsimp only
    rw [ite_eq_right good, sum_empty, mul_zero]

/-- Reindex the actual prime-complement switch by its three ordered prime
factors, then extend to the nonnegative ambient sum used for the analysis. -/
theorem switchedPhysicalSum_le_ambient {N radius : ℕ} (positive : 0 < N) :
    (∑ n ∈ (siftedPrimeInputs N).filter (fun n => ¬n ≤ radius),
      quadraticPrimeWeight N n * switchedPhysicalTripleCharge N radius n) ≤
      ∑ t ∈ switchedAmbientTriples N, switchedOrderedSummand N radius t.1 t.2.1 t.2.2 := by
  let inputs := (siftedPrimeInputs N).filter (fun n => ¬n ≤ radius)
  let source := inputs.sigma (actualOrderedTriples N)
  let tripleOf (item : Σ _ : ℕ, ℕ × ℕ × ℕ) := item.2
  have inRange (n : ℕ) (member : n ∈ inputs) : n < N :=
    mem_range.mp (mem_filter.mp (mem_filter.mp member).1).1
  have sourceSum :
      (∑ n ∈ inputs, quadraticPrimeWeight N n * switchedPhysicalTripleCharge N radius n) =
        ∑ item ∈ source, switchedOrderedSummand N radius item.2.1 item.2.2.1 item.2.2.2 := by
    rw [show source = inputs.sigma (actualOrderedTriples N) from rfl, sum_sigma]
    exact sum_congr rfl (fun n member => actualOrderedTriples_sum N radius n (inRange n member))
  change (∑ n ∈ inputs, _) ≤ _
  rw [sourceSum]
  apply sum_le_sum_of_injOn tripleOf
  · rintro ⟨n, t⟩ inFirst ⟨m, u⟩ inSecond same
    change t = u at same
    subst u
    have first := mem_sigma.mp inFirst
    have second := mem_sigma.mp inSecond
    have firstFrom := (actualOrderedTriples_supported first.2).1
    have secondFrom := (actualOrderedTriples_supported second.2).1
    change t.1 * t.2.1 * t.2.2 = N - n at firstFrom
    change t.1 * t.2.1 * t.2.2 = N - m at secondFrom
    obtain rfl : n = m := by
      have := inRange n first.1
      have := inRange m second.1
      omega
    rfl
  · intro t inImage
    obtain ⟨⟨n, u⟩, inSource, rfl⟩ := mem_image.mp inImage
    obtain ⟨inInputs, inTriples⟩ := mem_sigma.mp inSource
    obtain ⟨product, shortPrime, firstPrime, secondPrime, shortAbove, firstAbove, secondAbove⟩ :=
      actualOrderedTriples_supported inTriples
    change u.1 * u.2.1 * u.2.2 = N - n at product
    have nWithin := inRange n inInputs
    have nPositive := (mem_filter.mp (mem_filter.mp inInputs).1).2.1.pos
    change 0 < n at nPositive
    have productBelow : u.1 * u.2.1 * u.2.2 < N := by omega
    have le_mul (a b : ℕ) (one : 1 ≤ b) : a ≤ a * b := by
      simpa only [mul_one] using Nat.mul_le_mul_left a one
    have shortLe : u.1 ≤ u.1 * u.2.1 * u.2.2 :=
      (le_mul _ _ firstPrime.one_le).trans (le_mul _ _ secondPrime.one_le)
    have firstLe : u.2.1 ≤ u.1 * u.2.1 * u.2.2 := by
      rw [Nat.mul_comm u.1 u.2.1]
      exact (le_mul _ _ shortPrime.one_le).trans (le_mul _ _ secondPrime.one_le)
    have secondLe : u.2.2 ≤ u.1 * u.2.1 * u.2.2 := by
      rw [Nat.mul_comm (u.1 * u.2.1) u.2.2]
      exact le_mul _ _ (Nat.mul_pos shortPrime.pos firstPrime.pos)
    refine mem_filter.mpr ⟨?_, productBelow, shortAbove, firstAbove, secondAbove⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (shortLe.trans_lt productBelow), shortPrime⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (firstLe.trans_lt productBelow), firstPrime⟩,
        mem_filter.mpr ⟨mem_range.mpr (secondLe.trans_lt productBelow), secondPrime⟩⟩⟩
  · exact fun _ _ => le_rfl
  · intro _ _ _
    exact switchedOrderedSummand_nonnegative positive

#print axioms switchedPhysicalSum_le_ambient

end

end UnifiedSievePilot
