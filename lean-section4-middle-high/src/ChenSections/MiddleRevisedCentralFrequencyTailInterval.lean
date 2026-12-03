import ChenSections.MiddleRevisedCentralFrequencyPairSieve
import ChenSections.MiddleRevisedCentralFrequencyWeightFactors
import ChenSections.MiddleRevisedCentralSelbergG7Factors

namespace ChenSections.MiddleRevised

open Finset
open scoped Classical

noncomputable section

/-- The primes used in the second-order upper bound for the high conductor intervals. -/
def commonFrequencySmallExcludedPrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => 7 < p ∧ p < 101)

def commonFrequencySmallPrimeRange : Finset ℕ := (Ioo 7 101).filter Nat.Prime

theorem commonFrequency_smallExcludedPrimes_subset (N : ℕ) :
    commonFrequencySmallExcludedPrimes N ⊆ commonFrequencySmallPrimeRange := by
  intro p member
  obtain ⟨factor, above, below⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨above, below⟩, Nat.prime_of_mem_primeFactors factor⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_smallExcludedPrimes_bounds (N : ℕ) :
    (commonFrequencySmallExcludedPrimes N).card ≤ 21 ∧
      (∑ p ∈ commonFrequencySmallExcludedPrimes N, 1 / (p : ℝ)) ≤ 2 / 3 := by
  have card : commonFrequencySmallPrimeRange.card = 21 := by decide +kernel
  have rational : (∑ p ∈ commonFrequencySmallPrimeRange, 1 / (p : ℚ)) ≤ 2 / 3 := by decide +kernel
  have real : (∑ p ∈ commonFrequencySmallPrimeRange, 1 / (p : ℝ)) ≤ 2 / 3 := by
    have casted := (Rat.cast_le (K := ℝ)).mpr rational
    push_cast at casted
    exact casted
  exact ⟨(Finset.card_le_card (commonFrequency_smallExcludedPrimes_subset N)).trans card.le,
    (Finset.sum_le_sum_of_subset_of_nonneg (commonFrequency_smallExcludedPrimes_subset N)
      (fun _ _ _ => by positivity)).trans real⟩

theorem commonFrequency_pair_reciprocal_le (primes : Finset ℕ) :
    (∑ pair ∈ primes.offDiag, 1 / ((pair.1 * pair.2 : ℕ) : ℝ)) ≤
      (∑ p ∈ primes, 1 / (p : ℝ)) ^ 2 := by
  have inclusion : primes.offDiag ⊆ primes ×ˢ primes := by
    intro pair member
    obtain ⟨first, second, _⟩ := Finset.mem_offDiag.mp member
    exact Finset.mem_product.mpr ⟨first, second⟩
  calc
    _ ≤ ∑ pair ∈ primes ×ˢ primes, 1 / ((pair.1 * pair.2 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun _ _ _ => by positivity)
    _ = _ := by
      rw [Finset.sum_product, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [Nat.cast_mul, one_div, mul_inv_rev, mul_comm]

/-- The mod-210 interval estimate after sieving any at most 21 odd tail primes through pairs. -/
theorem commonFrequency_sieved_interval_card_le (primes : Finset ℕ) {lower upper : ℝ}
    (lowerNonneg : 0 ≤ lower) (ordered : lower ≤ upper) (card : primes.card ≤ 21)
    (chosen : ∀ p ∈ primes, p.Prime ∧ 7 < p) :
    let sigma := ∑ p ∈ primes, 1 / (p : ℝ)
    (((commonFrequencyCoprimeInterval lower upper).filter (fun n => ∀ p ∈ primes, ¬ p ∣ n)).card : ℝ) ≤
      ((8 / 35) * (upper - lower)) * (1 - sigma + sigma ^ 2 / 2) + 232 * (106 / 35) := by
  intro sigma
  let points := commonFrequencyCoprimeInterval lower upper
  let density := (8 / 35) * (upper - lower)
  have densityNonneg : 0 ≤ density := mul_nonneg (by norm_num) (sub_nonneg.mpr ordered)
  have dCoprime (p : ℕ) (member : p ∈ primes) : p.Coprime 210 :=
    (upperSwitchSelbergPrime_coprime210_iff (chosen p member).1).mpr (chosen p member).2
  have plain := (abs_le.mp (commonFrequency_coprimeInterval_card_error lowerNonneg ordered)).2
  change (points.card : ℝ) - density ≤ 106 / 35 at plain
  have singlePoint (p : ℕ) (member : p ∈ primes) :
      density * (1 / (p : ℝ)) - 106 / 35 ≤ ((points.filter (fun n => p ∣ n)).card : ℝ) := by
    have error := (abs_le.mp (commonFrequency_coprimeInterval_dvd_error lowerNonneg ordered
      (chosen p member).1.pos (dCoprime p member))).1
    change -(106 / 35 : ℝ) ≤ ((points.filter (fun n => p ∣ n)).card : ℝ) - density / p at error
    linarith only [error, mul_one_div density (p : ℝ)]
  have singleSum := Finset.sum_le_sum singlePoint
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at singleSum
  change density * sigma - (primes.card : ℝ) * (106 / 35) ≤ _ at singleSum
  have pairPoint (pair : ℕ × ℕ) (member : pair ∈ primes.offDiag) :
      ((points.filter (fun n => pair.1 * pair.2 ∣ n)).card : ℝ) ≤
        density * (1 / ((pair.1 * pair.2 : ℕ) : ℝ)) + 106 / 35 := by
    obtain ⟨first, second, _⟩ := Finset.mem_offDiag.mp member
    have error := (abs_le.mp (commonFrequency_coprimeInterval_dvd_error lowerNonneg ordered
      (Nat.mul_pos (chosen pair.1 first).1.pos (chosen pair.2 second).1.pos)
      (Nat.coprime_mul_iff_left.mpr ⟨dCoprime pair.1 first, dCoprime pair.2 second⟩))).2
    change ((points.filter (fun n => pair.1 * pair.2 ∣ n)).card : ℝ) -
      density / ((pair.1 * pair.2 : ℕ) : ℝ) ≤ 106 / 35 at error
    linarith only [error, mul_one_div density ((pair.1 * pair.2 : ℕ) : ℝ)]
  have pairSum := Finset.sum_le_sum pairPoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at pairSum
  have pairMass := mul_le_mul_of_nonneg_left (commonFrequency_pair_reciprocal_le primes) densityNonneg
  change density * (∑ pair ∈ primes.offDiag, 1 / ((pair.1 * pair.2 : ℕ) : ℝ)) ≤ density * sigma ^ 2 at pairMass
  have cardReal : (primes.card : ℝ) ≤ 21 := by exact_mod_cast card
  have pairs : primes.offDiag.card ≤ 420 := by
    have identity : primes.card * primes.card - primes.card = primes.card * (primes.card - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [Finset.offDiag_card, identity]
    exact Nat.mul_le_mul card (by omega : primes.card - 1 ≤ 20)
  have pairsReal : (primes.offDiag.card : ℝ) ≤ 420 := by exact_mod_cast pairs
  have Bonferroni := commonFrequency_pair_sieve points primes (fun _ => 1) (fun _ _ => zero_le_one)
    (fun p member => (chosen p member).1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at Bonferroni
  calc
    _ ≤ density - density * sigma + density * sigma ^ 2 / 2 +
        232 * (106 / 35) := by linarith only [plain, singleSum, pairSum, pairMass, cardReal, pairsReal, Bonferroni]
    _ = _ := by ring

/-- The tilting factor is absorbed into the leading length coefficient of the coprime count. -/
theorem commonFrequency_tail_interval_card_le (N : ℕ) {lower upper W : ℝ}
    (lowerNonneg : 0 ≤ lower) (ordered : lower ≤ upper) (weightNonneg : 0 ≤ W) (weightUpper : W ≤ 1.4)
    (weightExp : W ≤ Real.exp (22 * (∑ p ∈ commonFrequencySmallExcludedPrimes N, 1 / (p : ℝ)) / 27)) :
    W * (((commonFrequencyCoprimeInterval lower upper).filter (fun n => n.Coprime N)).card : ℝ) ≤
      (8 / 35) * (upper - lower) + 1.4 * 232 * (106 / 35) := by
  let primes := commonFrequencySmallExcludedPrimes N
  let points := commonFrequencyCoprimeInterval lower upper
  let sigma := ∑ p ∈ primes, 1 / (p : ℝ)
  have chosen (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 7 < p := by
    obtain ⟨factor, above, _⟩ := Finset.mem_filter.mp member
    exact ⟨Nat.prime_of_mem_primeFactors factor, above⟩
  have bounds := commonFrequency_smallExcludedPrimes_bounds N
  have count := commonFrequency_sieved_interval_card_le primes lowerNonneg ordered bounds.1 chosen
  have inclusion : points.filter (fun n => n.Coprime N) ⊆ points.filter (fun n => ∀ p ∈ primes, ¬ p ∣ n) := by
    intro n member
    obtain ⟨interval, coprime⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨interval, fun p chosen => ?_⟩
    have divides := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp chosen).1
    exact ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp chosen).1).coprime_iff_not_dvd).mp
      (coprime.of_dvd_right divides).symm
  have leading := commonFrequency_weighted_bonferroni_density (sigma := sigma) (W := W)
    (by unfold sigma; positivity) bounds.2 weightExp
  calc
    _ ≤ W * ((8 / 35) * (upper - lower) * (1 - sigma + sigma ^ 2 / 2) + 232 * (106 / 35)) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Finset.card_le_card inclusion)).trans count) weightNonneg
    _ = ((8 / 35) * (upper - lower)) * (W * (1 - sigma + sigma ^ 2 / 2)) + W * (232 * (106 / 35)) := by ring
    _ ≤ ((8 / 35) * (upper - lower)) * 1 + 1.4 * (232 * (106 / 35)) := add_le_add
      (mul_le_mul_of_nonneg_left leading (mul_nonneg (by norm_num) (sub_nonneg.mpr ordered)))
      (mul_le_mul_of_nonneg_right weightUpper (by norm_num))
    _ = _ := by ring

#print axioms commonFrequency_smallExcludedPrimes_bounds
#print axioms commonFrequency_sieved_interval_card_le
#print axioms commonFrequency_tail_interval_card_le

end

end ChenSections.MiddleRevised
