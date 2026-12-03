import ChenSections.MiddleRevisedCentralFrequencyLowCount

namespace ChenSections.MiddleRevised

open Finset
open scoped Classical

noncomputable section

/-- The interval `(lower, upper]` on the units modulo 210. -/
def commonFrequencyCoprimeInterval (lower upper : ℝ) : Finset ℕ :=
  commonFrequencyCoprimePrefix upper \ commonFrequencyCoprimePrefix lower

theorem mem_commonFrequencyCoprimeInterval {lower upper : ℝ} {n : ℕ} :
    n ∈ commonFrequencyCoprimeInterval lower upper ↔
      0 < n ∧ lower < (n : ℝ) ∧ (n : ℝ) ≤ upper ∧ n.Coprime 210 := by
  simp only [commonFrequencyCoprimeInterval, Finset.mem_sdiff, mem_commonFrequencyCoprimePrefix]
  constructor
  · rintro ⟨⟨positive, below, coprime⟩, excluded⟩
    exact ⟨positive, lt_of_not_ge (fun above => excluded ⟨positive, above, coprime⟩), below, coprime⟩
  · rintro ⟨positive, above, below, coprime⟩
    exact ⟨⟨positive, below, coprime⟩, fun excluded => above.not_ge excluded.2.1⟩

theorem commonFrequency_coprimeInterval_card_error {lower upper : ℝ}
    (lowerNonneg : 0 ≤ lower) (ordered : lower ≤ upper) :
    |((commonFrequencyCoprimeInterval lower upper).card : ℝ) - (8 / 35) * (upper - lower)| ≤ 106 / 35 := by
  have prefixSubset : commonFrequencyCoprimePrefix lower ⊆ commonFrequencyCoprimePrefix upper := by
    intro n member
    obtain ⟨positive, below, coprime⟩ := mem_commonFrequencyCoprimePrefix.mp member
    exact mem_commonFrequencyCoprimePrefix.mpr ⟨positive, below.trans ordered, coprime⟩
  unfold commonFrequencyCoprimeInterval
  rw [Finset.card_sdiff_of_subset prefixSubset, Nat.cast_sub (Finset.card_le_card prefixSubset)]
  simp only [commonFrequency_coprimePrefix_card_eq]
  have first := abs_le.mp (upperSwitchSelbergCoprimeCount_error lowerNonneg)
  have last := abs_le.mp (upperSwitchSelbergCoprimeCount_error (lowerNonneg.trans ordered))
  exact abs_le.mpr ⟨by linarith only [first.2, last.1], by linarith only [first.1, last.2]⟩

private theorem commonFrequency_coprimeInterval_dvd_card {lower upper : ℝ} {d : ℕ}
    (dPos : 0 < d) (dCoprime : d.Coprime 210) :
    ((commonFrequencyCoprimeInterval lower upper).filter (fun n => d ∣ n)).card =
      (commonFrequencyCoprimeInterval (lower / d) (upper / d)).card := by
  have positive : (0 : ℝ) < d := Nat.cast_pos.mpr dPos
  symm
  apply Finset.card_bij (fun q _ => d * q)
  · intro q member
    obtain ⟨qPos, above, below, qCoprime⟩ := mem_commonFrequencyCoprimeInterval.mp member
    apply Finset.mem_filter.mpr
    refine ⟨mem_commonFrequencyCoprimeInterval.mpr ⟨Nat.mul_pos dPos qPos, ?_, ?_,
      Nat.coprime_mul_iff_left.mpr ⟨dCoprime, qCoprime⟩⟩, dvd_mul_right d q⟩
    · rw [Nat.cast_mul, mul_comm]
      exact (div_lt_iff₀ positive).mp above
    · rw [Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ positive).mp below
  · intro p _ q _ equal
    exact Nat.eq_of_mul_eq_mul_left dPos equal
  · intro n member
    obtain ⟨interval, q, rfl⟩ := Finset.mem_filter.mp member
    obtain ⟨prodPos, above, below, prodCoprime⟩ := mem_commonFrequencyCoprimeInterval.mp interval
    refine ⟨q, mem_commonFrequencyCoprimeInterval.mpr ⟨Nat.pos_of_ne_zero (fun zero => by simp [zero] at prodPos),
      ?_, ?_, (Nat.coprime_mul_iff_left.mp prodCoprime).2⟩, rfl⟩
    · rw [div_lt_iff₀ positive, mul_comm, ← Nat.cast_mul]
      exact above
    · rw [le_div_iff₀ positive, mul_comm, ← Nat.cast_mul]
      exact below

/-- Divisible points have the same interval discrepancy after scaling by the modulus. -/
theorem commonFrequency_coprimeInterval_dvd_error {lower upper : ℝ} {d : ℕ}
    (lowerNonneg : 0 ≤ lower) (ordered : lower ≤ upper) (dPos : 0 < d) (dCoprime : d.Coprime 210) :
    |(((commonFrequencyCoprimeInterval lower upper).filter (fun n => d ∣ n)).card : ℝ) -
      ((8 / 35) * (upper - lower)) / d| ≤ 106 / 35 := by
  rw [commonFrequency_coprimeInterval_dvd_card dPos dCoprime]
  rw [show ((8 / 35 : ℝ) * (upper - lower)) / d = (8 / 35) * (upper / d - lower / d) by ring]
  exact commonFrequency_coprimeInterval_card_error (div_nonneg lowerNonneg (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right ordered (Nat.cast_nonneg _))

private theorem commonFrequency_sum_indicator {α : Type*} (points : Finset α) (weight : α → ℝ) (keep : α → Prop)
    [DecidablePred keep] :
    (∑ n ∈ points, weight n * (if keep n then 1 else 0)) = ∑ n ∈ points.filter keep, weight n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases accepted : keep n <;> simp [accepted]

/-- Pairwise inclusion--exclusion applies pointwise and preserves any nonnegative weight. -/
theorem commonFrequency_pair_sieve (points primes : Finset ℕ) (weight : ℕ → ℝ)
    (nonneg : ∀ n ∈ points, 0 ≤ weight n) (prime : ∀ p ∈ primes, p.Prime) :
    (∑ n ∈ points.filter (fun n => ∀ p ∈ primes, ¬ p ∣ n), weight n) ≤
      (∑ n ∈ points, weight n) - (∑ p ∈ primes, ∑ n ∈ points.filter (fun n => p ∣ n), weight n) +
      (∑ pair ∈ primes.offDiag, ∑ n ∈ points.filter (fun n => pair.1 * pair.2 ∣ n), weight n) / 2 := by
  let single (n p : ℕ) : ℝ := if p ∣ n then 1 else 0
  let pairTerm (n : ℕ) (pair : ℕ × ℕ) : ℝ := if pair.1 * pair.2 ∣ n then 1 else 0
  have pointwise (n : ℕ) : (if ∀ p ∈ primes, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      1 - (∑ p ∈ primes, single n p) + (∑ pair ∈ primes.offDiag, pairTerm n pair) / 2 := by
    let hits := primes.filter (fun p => p ∣ n)
    have singleEq : (∑ p ∈ primes, single n p) = (hits.card : ℝ) := by
      unfold single
      rw [← Finset.sum_filter]
      simp [hits]
    have pairEq : (∑ pair ∈ primes.offDiag, pairTerm n pair) = (hits.offDiag.card : ℝ) := by
      have filterEq : primes.offDiag.filter (fun pair => pair.1 * pair.2 ∣ n) = hits.offDiag := by
        ext pair
        simp only [Finset.mem_filter, Finset.mem_offDiag, hits]
        constructor
        · rintro ⟨⟨first, second, distinct⟩, divides⟩
          exact ⟨⟨first, (dvd_mul_right pair.1 pair.2).trans divides⟩,
            ⟨second, (dvd_mul_left pair.2 pair.1).trans divides⟩, distinct⟩
        · rintro ⟨⟨first, firstDvd⟩, ⟨second, secondDvd⟩, distinct⟩
          have coprime := (prime pair.1 first).coprime_iff_not_dvd.mpr (fun divides =>
            distinct ((Nat.prime_dvd_prime_iff_eq (prime pair.1 first) (prime pair.2 second)).mp divides))
          exact ⟨⟨first, second, distinct⟩, coprime.mul_dvd_of_dvd_of_dvd firstDvd secondDvd⟩
      unfold pairTerm
      rw [← Finset.sum_filter, filterEq]
      simp
    rw [singleEq, pairEq, Finset.offDiag_card]
    by_cases avoid : ∀ p ∈ primes, ¬p ∣ n
    · have empty : hits = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p member
        exact avoid p (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2
      rw [empty]
      split <;> norm_num
    · have hit : 0 < hits.card := by
        push Not at avoid
        obtain ⟨p, member, divides⟩ := avoid
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨member, divides⟩⟩
      rw [ite_eq_right avoid]
      have productGe : hits.card ≤ hits.card * hits.card := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left hits.card (by omega : 1 ≤ hits.card)
      rw [Nat.cast_sub productGe, Nat.cast_mul]
      rcases eq_or_lt_of_le (show 1 ≤ hits.card by omega) with one | two
      · rw [← one]
        norm_num
      · have twoReal : (2 : ℝ) ≤ hits.card := by exact_mod_cast two
        nlinarith only [mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ hits.card by linarith)) (sub_nonneg.mpr twoReal)]
  have singleSum : (∑ n ∈ points, weight n * (∑ p ∈ primes, single n p)) =
      ∑ p ∈ primes, ∑ n ∈ points.filter (fun n => p ∣ n), weight n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => commonFrequency_sum_indicator points weight (fun n => p ∣ n))
  have pairSum : (∑ n ∈ points, weight n * (∑ pair ∈ primes.offDiag, pairTerm n pair)) =
      ∑ pair ∈ primes.offDiag, ∑ n ∈ points.filter (fun n => pair.1 * pair.2 ∣ n), weight n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun pair _ => commonFrequency_sum_indicator points weight (fun n => pair.1 * pair.2 ∣ n))
  rw [← commonFrequency_sum_indicator points weight (fun n => ∀ p ∈ primes, ¬ p ∣ n)]
  calc
    _ ≤ ∑ n ∈ points, weight n * (1 - (∑ p ∈ primes, single n p) +
        (∑ pair ∈ primes.offDiag, pairTerm n pair) / 2) :=
      Finset.sum_le_sum (fun n member => mul_le_mul_of_nonneg_left (pointwise n) (nonneg n member))
    _ = _ := by simp only [mul_add, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, singleSum, pairSum]

#print axioms commonFrequency_coprimeInterval_dvd_error
#print axioms commonFrequency_pair_sieve

end

end ChenSections.MiddleRevised
