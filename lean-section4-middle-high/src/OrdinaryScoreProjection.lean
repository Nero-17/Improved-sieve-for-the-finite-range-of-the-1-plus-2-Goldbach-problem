import RosserAverage
import OrdinaryPrefix
import SieveScore

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinaryHeadInputs (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ p.Coprime N ∧ 2 ≤ N - p ∧
    ∀ q ∈ (N - p).primeFactors, q ≤ 7 → False

def actualOrdinaryDeduction (N : ℕ) : ℝ :=
  ∑ p ∈ siftedPrimeInputs N, quadraticPrimeWeight N p *
    ((∑ q ∈ (N - p).primeFactors, centralOrdinaryComplementMark (log (N : ℝ)) q) +
      ∑ q ∈ (N - p).primeFactors.filter (fun q => q * q ∣ N - p),
        centralOrdinaryComplementSquare (log (N : ℝ)) q)

private theorem quadraticPrimeWeight_nonnegative {N p : ℕ} (prime : p.Prime) (ltN : p < N) :
    0 ≤ quadraticPrimeWeight N p := by
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ratio : (p : ℝ) / N ≤ 1 := (div_le_one positive).mpr (by exact_mod_cast ltN.le)
  exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast prime.one_le)) (by positivity))
    (sub_nonneg.mpr ratio)

private theorem actual_ordinary_sift_filter {N : ℕ} (cutoffAboveHead : 7 ≤ exp ((3 / 32) * log (N : ℝ))) :
    let cutoff := exp ((3 / 32) * log (N : ℝ))
    siftedPrimeInputs N = (ordinaryHeadInputs N).filter
      (fun p => ∀ q ∈ ordinaryPrimePrefix ⌊cutoff⌋₊, ¬q ∣ N - p) := by
  intro cutoff
  ext p
  simp only [siftedPrimeInputs, ordinaryHeadInputs, mem_filter]
  constructor
  · rintro ⟨pRange, pPrime, coprime, complement, sifted⟩
    refine ⟨⟨pRange, pPrime, coprime, complement, ?_⟩, ?_⟩
    · intro q member below
      have belowReal : (q : ℝ) ≤ 7 := by exact_mod_cast below
      exact (not_lt_of_ge (belowReal.trans cutoffAboveHead)) (sifted q member)
    · intro q member divisor
      have inPrefix := mem_filter.mp member
      have qPrime := inPrefix.2.2
      have qBelowFloor : q ≤ ⌊cutoff⌋₊ := Nat.le_of_lt_succ (mem_range.mp inPrefix.1)
      have qBelow := (Nat.le_floor_iff (exp_pos _).le).mp qBelowFloor
      have qFactor : q ∈ (N - p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨qPrime, divisor, by omega⟩
      exact (not_lt_of_ge qBelow) (sifted q qFactor)
  · rintro ⟨⟨pRange, pPrime, coprime, complement, head⟩, tail⟩
    refine ⟨pRange, pPrime, coprime, complement, ?_⟩
    intro q member
    have ⟨qPrime, qDivides, _⟩ := Nat.mem_primeFactors.mp member
    by_contra! below
    have qAbove : 7 < q := Nat.lt_of_not_ge (head q member)
    have qBelowFloor := (Nat.le_floor_iff (exp_pos _).le).mpr below
    exact tail q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le qBelowFloor), qAbove, qPrime⟩) qDivides

/-- The actual ordinary score receives the lower Rosser average for the
unmarked term and subtracts the genuine marked and square scores. -/
theorem actualOrdinaryScore_ge_averaged_lower {N : ℕ}
    (cutoffAboveHead : 7 ≤ exp ((3 / 32) * log (N : ℝ))) :
    let cutoff := exp ((3 / 32) * log (N : ℝ))
    let primes := ordinaryPrimePrefix ⌊cutoff⌋₊
    (∑ p ∈ ordinaryHeadInputs N,
       quadraticPrimeWeight N p * (averagedRosserBounds primes (log (N : ℝ))
         (ordinaryUnmarkedLevel (log (N : ℝ))) (primes.sort (· ≥ ·)) (N - p)).1) -
       actualOrdinaryDeduction N ≤ actualOrdinaryScore N := by
  classical
  intro cutoff primes
  have identity : actualOrdinaryScore N =
      (∑ p ∈ siftedPrimeInputs N, quadraticPrimeWeight N p) - actualOrdinaryDeduction N := by
    unfold actualOrdinaryScore actualOrdinaryDeduction
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold revisedUpperPointScore
    ring
  rw [identity]
  apply sub_le_sub_right
  rw [actual_ordinary_sift_filter cutoffAboveHead, sum_filter]
  apply sum_le_sum
  intro p pMember
  have pRange := mem_range.mp (mem_filter.mp pMember).1
  have pPrime := (mem_filter.mp pMember).2.1
  have lower := (averagedRosser_sandwich primes (log (N : ℝ))
    (ordinaryUnmarkedLevel (log (N : ℝ))) (primes.sort (· ≥ ·)) (N - p)).1
  have support : (∀ q ∈ primes.sort (· ≥ ·), ¬q ∣ N - p) ↔
      (∀ q ∈ primes, ¬q ∣ N - p) := by simp
  by_cases tail : ∀ q ∈ primes, ¬q ∣ N - p
  · rw [if_pos (support.mpr tail)] at lower
    change _ ≤ if (∀ q ∈ primes, ¬q ∣ N - p) then _ else _
    rw [if_pos tail]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left lower (quadraticPrimeWeight_nonnegative pPrime pRange)
  · rw [if_neg (mt support.mp tail)] at lower
    change _ ≤ if (∀ q ∈ primes, ¬q ∣ N - p) then _ else _
    rw [if_neg tail]
    simpa only [mul_zero] using mul_le_mul_of_nonneg_left lower (quadraticPrimeWeight_nonnegative pPrime pRange)

#print axioms actualOrdinaryScore_ge_averaged_lower

end

end UnifiedSievePilot
