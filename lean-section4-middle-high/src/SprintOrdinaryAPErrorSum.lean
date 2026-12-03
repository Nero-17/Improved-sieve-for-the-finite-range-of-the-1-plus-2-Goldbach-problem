import SprintOrdinaryAPNormalized

namespace UnifiedSievePilot

open Finset MeasureTheory Real
open scoped Classical

noncomputable section

/-- If the marked modulus is forbidden by the actual coprimality condition,
all head inclusion-exclusion terms are already zero. -/
theorem ordinaryHeadAPError_zero_of_not_coprime {N modulus : ℕ}
    (forbidden : ¬ N.Coprime modulus) (bases : Finset ℕ) :
    ordinaryHeadAPError N modulus bases = 0 := by
  unfold ordinaryHeadAPError
  apply sum_eq_zero
  intro subset _
  have nonunit : ¬ N.Coprime (modulus * ∏ p ∈ subset, p) :=
    fun actual => forbidden (Nat.coprime_mul_iff_right.mp actual).1
  rw [ordinaryPrunedAPError_zero_of_not_coprime nonunit, mul_zero]

theorem ordinaryRosserAPError_zero_of_not_coprime {N mark : ℕ}
    (forbidden : ¬ N.Coprime mark) (bases coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ) :
    ordinaryRosserAPError N mark bases coordinates parity level = 0 := by
  unfold ordinaryRosserAPError
  apply sum_eq_zero
  intro word _
  have nonunit : ¬ N.Coprime (mark * word.prod) :=
    fun actual => forbidden (Nat.coprime_mul_iff_right.mp actual).1
  rw [ordinaryHeadAPError_zero_of_not_coprime nonunit, mul_zero]

/-- The actual signed AP remainder, bounded using precisely the accepted
Rosser word mass and the absolute errors of its active head moduli. -/
theorem ordinaryRosserAPError_le_of_raw_prices (N mark : ℕ) (bases coordinates : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) (price : List ℕ → Finset ℕ → ℝ)
    (eachPrice : ∀ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
      0 < ordinaryWordProbability coordinates parity (log (N : ℝ)) level word →
        ∀ subset ∈ (ordinaryActiveHead N).powerset,
          |ordinaryPrunedAPError N (mark * word.prod * ∏ p ∈ subset, p) bases| ≤ price word subset) :
    |ordinaryRosserAPError N mark bases coordinates parity level| ≤
      ∑ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
        ordinaryWordProbability coordinates parity (log (N : ℝ)) level word *
          ∑ subset ∈ (ordinaryActiveHead N).powerset, price word subset := by
  unfold ordinaryRosserAPError
  calc
    _ ≤ ∑ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
        |ordinaryWordProbability coordinates parity (log (N : ℝ)) level word *
          ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro word member
      have nonnegative : 0 ≤ ordinaryWordProbability coordinates parity (log (N : ℝ)) level word :=
        measureReal_nonneg
      rw [abs_mul, abs_mul, abs_of_nonneg nonnegative]
      have unitSign : |ordinaryWordSign word| = 1 := by
        unfold ordinaryWordSign
        split <;> norm_num
      rw [unitSign, mul_one]
      rcases nonnegative.eq_or_lt with zero | positive
      · rw [← zero, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ nonnegative
        unfold ordinaryHeadAPError
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro subset present
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact eachPrice word member positive subset present

#print axioms ordinaryRosserAPError_zero_of_not_coprime
#print axioms ordinaryRosserAPError_le_of_raw_prices

end

end UnifiedSievePilot
