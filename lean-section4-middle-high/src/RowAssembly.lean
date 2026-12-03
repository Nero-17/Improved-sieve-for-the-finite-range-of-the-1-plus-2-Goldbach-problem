import SieveScore

open Real Finset
open scoped BigOperators Classical

namespace UnifiedSievePilot

noncomputable section

def sievePrimes (N : ℕ) : Finset ℕ :=
  ((range (⌊exp ((3 / 32) * log (N : ℝ))⌋₊ + 1)).filter fun p =>
    p.Prime ∧ 2 < p ∧ ¬p ∣ N)

def sieveScale (N : ℕ) : ℝ :=
  ((N : ℝ) / 6) * ∏ p ∈ sievePrimes N, (1 - 1 / ((p : ℝ) - 1))

theorem sieveScale_pos {N : ℕ} (positive : 0 < N) : 0 < sieveScale N := by
  unfold sieveScale
  apply mul_pos (div_pos (Nat.cast_pos.mpr positive) (by norm_num))
  apply Finset.prod_pos
  intro p hp
  have primeAboveTwo : (2 : ℝ) < p := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

structure SieveRow where
  left : ℚ
  right : ℚ
  ordinaryLower : ℚ
  switchedUpper : ℚ

def SieveRow.Contains (row : SieveRow) (N : ℕ) : Prop :=
  (row.left : ℝ) ≤ log (N : ℝ) ∧ log (N : ℝ) ≤ (row.right : ℝ)

/-- Row endpoints are about the actual sums, including the pointwise square
deduction and the exact ordered switched coefficient. -/
structure SieveRow.Bounds (row : SieveRow) : Prop where
  ordinary : ∀ N, Even N → row.Contains N →
    (row.ordinaryLower : ℝ) * sieveScale N ≤ actualOrdinaryScore N
  switched : ∀ N, Even N → row.Contains N →
    actualSwitchedScore N ≤ (row.switchedUpper : ℝ) * sieveScale N

theorem SieveRow.margin_of_bounds {row : SieveRow} (bounds : row.Bounds)
    {N : ℕ} (even : Even N) (contains : row.Contains N) :
    ((row.ordinaryLower : ℝ) - (row.switchedUpper : ℝ)) * sieveScale N ≤
      actualOrdinaryScore N - actualSwitchedScore N := by
  have comparison := sub_le_sub (bounds.ordinary N even contains) (bounds.switched N even contains)
  rwa [← sub_mul] at comparison

theorem SieveRow.strict_margin_of_bounds {row : SieveRow} (bounds : row.Bounds)
    (leftPositive : 0 < row.left) {margin : ℚ}
    (check : margin < row.ordinaryLower - row.switchedUpper)
    {N : ℕ} (even : Even N) (contains : row.Contains N) :
    (margin : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
  have lengthPositive := (show (0 : ℝ) < (row.left : ℝ) by exact_mod_cast leftPositive).trans_le contains.1
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have strict : (margin : ℝ) < (row.ordinaryLower : ℝ) - row.switchedUpper := by
    exact_mod_cast check
  exact (mul_lt_mul_of_pos_right strict (sieveScale_pos positive)).trans_le
    (SieveRow.margin_of_bounds bounds even contains)

theorem SieveRow.representation_of_bounds {row : SieveRow} (bounds : row.Bounds)
    (leftPositive : 0 < row.left) (gap : row.switchedUpper < row.ordinaryLower)
    {N : ℕ} (even : Even N) (contains : row.Contains N) :
    HasRepresentation N := by
  have lengthPositive := (show (0 : ℝ) < (row.left : ℝ) by exact_mod_cast leftPositive).trans_le contains.1
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have scalePositive := sieveScale_pos positive
  have gapReal : (row.switchedUpper : ℝ) < row.ordinaryLower := by exact_mod_cast gap
  have positiveGap := mul_pos (sub_pos.mpr gapReal) scalePositive
  exact representation_of_actual_scores lengthPositive
    (sub_pos.mp (positiveGap.trans_le (SieveRow.margin_of_bounds bounds even contains)))

def sampleRow : SieveRow :=
  ⟨4643 / 100, 4667 / 100, 232490021022 / 1000000000000, 232137855305 / 1000000000000⟩

theorem sampleRow_exact_margin :
    (352165717 : ℚ) / 1000000000000 =
      sampleRow.ordinaryLower - sampleRow.switchedUpper ∧
    (3 : ℚ) / 10000 < sampleRow.ordinaryLower - sampleRow.switchedUpper := by
  decide +kernel

theorem HasRepresentation.prime_or_distinct_product {N : ℕ} (result : HasRepresentation N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
      (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r) := by
  obtain ⟨p, prime, below, complement, squarefree, atMost⟩ := result
  have factorization : (∏ q ∈ (N - p).primeFactors, q) = N - p :=
    Nat.prod_primeFactors_of_squarefree squarefree
  have total : N = p + (N - p) := by omega
  rcases (show (N - p).primeFactors.card = 0 ∨ (N - p).primeFactors.card = 1 ∨
      (N - p).primeFactors.card = 2 by omega) with empty | single | pair
  · rw [Finset.card_eq_zero.mp empty, Finset.prod_empty] at factorization
    omega
  · obtain ⟨q, factors⟩ := Finset.card_eq_one.mp single
    have qMember : q ∈ (N - p).primeFactors := by simp [factors]
    have qPrime : q.Prime := Nat.prime_of_mem_primeFactors qMember
    rw [factors, Finset.prod_singleton] at factorization
    exact Or.inl ⟨p, q, prime, qPrime, by rwa [← factorization] at total⟩
  · obtain ⟨q, r, distinct, factors⟩ := Finset.card_eq_two.mp pair
    have qMember : q ∈ (N - p).primeFactors := by simp [factors]
    have rMember : r ∈ (N - p).primeFactors := by simp [factors]
    have qPrime : q.Prime := Nat.prime_of_mem_primeFactors qMember
    have rPrime : r.Prime := Nat.prime_of_mem_primeFactors rMember
    have product : q * r = N - p := by simpa [factors, distinct] using factorization
    exact Or.inr ⟨p, q, r, prime, qPrime, rPrime, distinct, by rwa [← product] at total⟩

#print axioms SieveRow.margin_of_bounds
#print axioms SieveRow.strict_margin_of_bounds
#print axioms SieveRow.representation_of_bounds
#print axioms sampleRow_exact_margin
#print axioms HasRepresentation.prime_or_distinct_product

end

end UnifiedSievePilot
