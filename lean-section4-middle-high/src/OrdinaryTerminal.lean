import OrdinaryScoreProjection
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def actualOrdinaryMarkDeduction (N : ℕ) : ℝ :=
  ∑ n ∈ siftedPrimeInputs N, quadraticPrimeWeight N n *
    ∑ q ∈ (N - n).primeFactors, centralOrdinaryComplementMark (log (N : ℝ)) q

def actualOrdinarySquareDeduction (N : ℕ) : ℝ :=
  ∑ n ∈ siftedPrimeInputs N, quadraticPrimeWeight N n *
    ∑ q ∈ (N - n).primeFactors.filter (fun q => q * q ∣ N - n),
      centralOrdinaryComplementSquare (log (N : ℝ)) q

theorem actualOrdinaryDeduction_eq_marks_add_squares (N : ℕ) :
    actualOrdinaryDeduction N = actualOrdinaryMarkDeduction N + actualOrdinarySquareDeduction N := by
  unfold actualOrdinaryDeduction actualOrdinaryMarkDeduction actualOrdinarySquareDeduction
  simp only [mul_add, sum_add_distrib]

def actualSquareProgression (N q : ℕ) : ℝ :=
  ∑ n ∈ (siftedPrimeInputs N).filter (fun n => q * q ∣ N - n), quadraticPrimeWeight N n

def actualSquareIndices (N : ℕ) : Finset ℕ :=
  (range (N.sqrt + 1)).filter
    (fun q => q.Prime ∧ exp ((3 / 32) * log (N : ℝ)) < (q : ℝ))

/-- Reversing the physical square sum leaves precisely prime-square moduli
between the moving cutoff and the integer square root of N. -/
theorem actualOrdinarySquareDeduction_eq_progressions (N : ℕ) :
    actualOrdinarySquareDeduction N =
      ∑ q ∈ actualSquareIndices N,
        centralOrdinaryComplementSquare (log (N : ℝ)) q * actualSquareProgression N q := by
  unfold actualOrdinarySquareDeduction actualSquareProgression
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n member
  have inputs := Finset.mem_filter.mp member
  have complement : N - n ≠ 0 := by have := inputs.2.2.2.1; omega
  have localFactors :
      (actualSquareIndices N).filter (fun q => q * q ∣ N - n) =
        (N - n).primeFactors.filter (fun q => q * q ∣ N - n) := by
    ext q
    simp only [actualSquareIndices, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, prime, _⟩, square⟩
      exact ⟨⟨prime, (dvd_mul_right q q).trans square, complement⟩, square⟩
    · rintro ⟨⟨prime, divides, _⟩, square⟩
      have bound := Nat.le_sqrt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero complement) square).trans (Nat.sub_le N n))
      exact ⟨⟨Nat.lt_succ_of_le bound, prime, inputs.2.2.2.2 q (Nat.mem_primeFactors.mpr ⟨prime, divides, complement⟩)⟩,
        square⟩
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  rw [localFactors]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem actualSquareProgression_nonneg (N q : ℕ) : 0 ≤ actualSquareProgression N q := by
  unfold actualSquareProgression
  apply sum_nonneg
  intro n member
  obtain ⟨inRange, prime, _, _, _⟩ := mem_filter.mp (mem_filter.mp member).1
  have below := mem_range.mp inRange
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ratio : (n : ℝ) / N ≤ 1 := (div_le_one positive).mpr (by exact_mod_cast below.le)
  exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast prime.one_le)) (by positivity))
    (sub_nonneg.mpr ratio)

theorem actualSquareProgression_zero_of_dvd {N q : ℕ} (prime : q.Prime) (divides : q ∣ N) :
    actualSquareProgression N q = 0 := by
  unfold actualSquareProgression
  apply sum_eq_zero
  intro n member
  obtain ⟨inputs, square⟩ := mem_filter.mp member
  obtain ⟨inRange, _, coprime, _, _⟩ := mem_filter.mp inputs
  have inputDivides : q ∣ n := by
    rw [← Nat.sub_sub_self (mem_range.mp inRange).le]
    exact Nat.dvd_sub divides ((dvd_mul_right q q).trans square)
  have gcdOne := Nat.dvd_gcd inputDivides divides
  rw [coprime.gcd_eq_one] at gcdOne
  exact False.elim (prime.not_dvd_one gcdOne)

theorem actualSiftedPrimeFactorCount {N n : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (complementLower : 2 ≤ N - n)
    (sifted : ∀ q ∈ (N - n).primeFactors, exp ((3 / 32) * log (N : ℝ)) < (q : ℝ)) :
    (N - n).primeFactors.card ≤ 10 := by
  let primes := (N - n).primeFactors
  have productLower :
      exp ((3 / 32) * log (N : ℝ)) ^ primes.card ≤ ∏ q ∈ primes, (q : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun q hq => (sifted q hq).le)
  have productUpper : (∏ q ∈ primes, (q : ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    dsimp only [primes]
    exact_mod_cast (Nat.le_of_dvd (show 0 < N - n by omega)
      (Nat.prod_primeFactors_dvd (N - n))).trans (Nat.sub_le N n)
  have logarithm := Real.log_le_log (pow_pos (exp_pos _) primes.card) (productLower.trans productUpper)
  rw [Real.log_pow, Real.log_exp] at logarithm
  have countBound : (primes.card : ℝ) ≤ (32 / 3 : ℝ) := by
    by_contra! greater
    have mulGreater := mul_lt_mul_of_pos_right greater lengthPositive
    nlinarith only [logarithm, mulGreater]
  change primes.card ≤ 10
  by_contra! tooLarge
  have castTooLarge : (11 : ℝ) ≤ primes.card := by exact_mod_cast (show 11 ≤ primes.card by omega)
  linarith only [castTooLarge, countBound]

private theorem actualHalfMark_bounds {N q : ℕ}
    (cutoff : exp ((3 / 32) * log (N : ℝ)) < (q : ℝ)) :
    0 ≤ centralOrdinaryComplementMark (log (N : ℝ)) q ∧
      centralOrdinaryComplementMark (log (N : ℝ)) q ≤ 1 / 2 := by
  have lower := revisedUpperLongWeight_nonneg (log (N : ℝ)) q
  have upper := revisedUpperLongWeight_le_one (log (N : ℝ)) q
  unfold revisedUpperLongWeight at lower upper
  rw [centralOrdinaryComplementMark, if_neg (not_le_of_gt cutoff), add_zero]
  constructor <;> linarith only [lower, upper]

/-- On actual sifted complements the total of the original root and half
marks is at most six. This sharpens the uniform restoration factor 19/3. -/
theorem actualRootAndMarks_le_six {N n : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (complementLower : 2 ≤ N - n)
    (sifted : ∀ q ∈ (N - n).primeFactors, exp ((3 / 32) * log (N : ℝ)) < (q : ℝ)) :
    1 + ∑ q ∈ (N - n).primeFactors, centralOrdinaryComplementMark (log (N : ℝ)) q ≤ 6 := by
  have marks := (sum_le_sum (s := (N - n).primeFactors)
    (fun q hq => (actualHalfMark_bounds (sifted q hq)).2))
  rw [sum_const, nsmul_eq_mul] at marks
  have count : ((N - n).primeFactors.card : ℝ) ≤ 10 := by
    exact_mod_cast actualSiftedPrimeFactorCount lengthPositive complementLower sifted
  linarith only [marks, count]

#print axioms actualOrdinarySquareDeduction_eq_progressions
#print axioms actualSquareProgression_zero_of_dvd
#print axioms actualRootAndMarks_le_six

end

end UnifiedSievePilot
