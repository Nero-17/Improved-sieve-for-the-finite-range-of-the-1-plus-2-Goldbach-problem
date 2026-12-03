import OrdinaryPrunedRosserProjection
import SwitchedBudgetAssembly

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

theorem switchedRadius_lt_ordinaryLowGate {length : ℝ} (positive : 0 < length) :
    switchedRadius length < exp ((21 / 80) * length) := by
  unfold switchedRadius
  have ratio : (1 + exp ((length - 75) / 3)) / (49 / 30 + exp ((length - 75) / 3)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact (mul_lt_of_lt_one_right (exp_pos _) ratio).trans
    (exp_lt_exp.mpr (by linarith only [positive]))

/-- Every prime eligible for the common refund has the actual ordinary
one-half mark. Its physical column is zero because it divides N. -/
theorem omittedSwitchedPrimes_subset_ordinaryLow {N : ℕ} (positive : 0 < log (N : ℝ)) :
    omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))) ⊆ ordinaryPrunedLowMarkIndices N := by
  intro p member
  obtain ⟨factor, cutoff, radius⟩ := mem_filter.mp member
  have prime := Nat.prime_of_mem_primeFactors factor
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at positive)
  have pBelow := Nat.le_of_dvd NPositive (Nat.dvd_of_mem_primeFactors factor)
  have low := radius.trans (switchedRadius_lt_ordinaryLowGate positive).le
  have mark := low.trans (exp_le_exp.mpr (by linarith only [positive] :
    (21 / 80 : ℝ) * log (N : ℝ) ≤ (65 / 192 : ℝ) * log (N : ℝ)))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le pBelow),
    prime, cutoff, mark⟩, low⟩

theorem ordinaryLowMarkCharge_add_refund_le {N : ℕ} (positive : 0 < log (N : ℝ))
    (bases : Finset ℕ) (price : ℕ → ℝ)
    (active : ∀ p ∈ ordinaryPrunedLowMarkIndices N,
      p ∉ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))) →
        ordinaryPrunedSievedColumn N p bases ≤ price p * sieveScale N)
    (refund : sampleOmittedRefund N ≤
      (∑ p ∈ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))), price p * sieveScale N) / 2) :
    (∑ p ∈ ordinaryPrunedLowMarkIndices N, ordinaryPrunedSievedColumn N p bases) / 2 +
      sampleOmittedRefund N ≤ (∑ p ∈ ordinaryPrunedLowMarkIndices N, price p * sieveScale N) / 2 := by
  let low := ordinaryPrunedLowMarkIndices N
  let omitted := omittedSwitchedPrimes N (switchedRadius (log (N : ℝ)))
  let kept := low.filter (· ∉ omitted)
  let column := fun p => ordinaryPrunedSievedColumn N p bases
  let budget := fun p => price p * sieveScale N
  have included : omitted ⊆ low := omittedSwitchedPrimes_subset_ordinaryLow positive
  have splitSupport : low.filter (· ∈ omitted) = omitted := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right, fun member => ⟨included member, member⟩⟩
  have fee : (∑ p ∈ omitted, column p) = 0 := by
    apply sum_eq_zero
    intro p member
    have factor := (mem_filter.mp member).1
    exact ordinaryPrunedSievedColumn_zero_of_dvd (Nat.prime_of_mem_primeFactors factor)
      (Nat.dvd_of_mem_primeFactors factor) bases
  have actualSplit := sum_filter_add_sum_filter_not low (· ∈ omitted) column
  have budgetSplit := sum_filter_add_sum_filter_not low (· ∈ omitted) budget
  rw [splitSupport, fee, zero_add] at actualSplit
  rw [splitSupport] at budgetSplit
  have activeSum : (∑ p ∈ kept, column p) ≤ ∑ p ∈ kept, budget p := by
    apply sum_le_sum
    intro p member
    obtain ⟨physical, absent⟩ := mem_filter.mp member
    exact active p physical absent
  change (∑ p ∈ low, column p) / 2 + sampleOmittedRefund N ≤ (∑ p ∈ low, budget p) / 2
  rw [← actualSplit, ← budgetSplit, add_div]
  exact (add_le_add (div_le_div_of_nonneg_right activeSum (by norm_num)) refund).trans_eq
    (add_comm _ _)

theorem sampleOmittedRefund_le_of_principal_columns {N : ℕ} (positive : 0 < log (N : ℝ))
    (price : ℕ → ℝ) (principal : ∀ p ∈ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))),
      1 / ((p : ℝ) - 1) ≤ price p) :
    sampleOmittedRefund N ≤
      (∑ p ∈ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))), price p * sieveScale N) / 2 := by
  let omitted := omittedSwitchedPrimes N (switchedRadius (log (N : ℝ)))
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at positive)
  have scaled : ∀ p ∈ omitted, (1 / ((p : ℝ) - 1)) * sieveScale N ≤ price p * sieveScale N :=
    fun p member => mul_le_mul_of_nonneg_right (principal p member) (sieveScale_pos numberPositive).le
  unfold sampleOmittedRefund switchedOmittedHalfMark
  change ((∑ p ∈ omitted, 1 / ((p : ℝ) - 1)) / 2) * sieveScale N ≤ _
  calc
    _ = (∑ p ∈ omitted, (1 / ((p : ℝ) - 1)) * sieveScale N) / 2 := by
      rw [← sum_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum scaled) (by norm_num)

/-- The refunded low columns, ordinary root and physical high columns
give the preterminal score required by the paired sieve budget. -/
theorem ordinaryPrunedMangoldtScore_ge_refunded_columns {N : ℕ}
    (positive : 0 < log (N : ℝ)) (bases : Finset ℕ) (lowColumnPrice : ℕ → ℝ)
    {rootPrice lowPrice highPrice : ℝ}
    (root : rootPrice * sieveScale N ≤ ordinaryPrunedSievedColumn N 1 bases)
    (lowActive : ∀ p ∈ ordinaryPrunedLowMarkIndices N,
      p ∉ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))) →
        ordinaryPrunedSievedColumn N p bases ≤ lowColumnPrice p * sieveScale N)
    (lowRefund : sampleOmittedRefund N ≤
      (∑ p ∈ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ))),
        lowColumnPrice p * sieveScale N) / 2)
    (lowBudget : (∑ p ∈ ordinaryPrunedLowMarkIndices N, lowColumnPrice p * sieveScale N) / 2 ≤
      lowPrice * sieveScale N)
    (high : ordinaryPrunedHighMarkPayment N bases ≤ highPrice * sieveScale N) :
    (rootPrice - lowPrice - highPrice) * sieveScale N + sampleOmittedRefund N ≤
      ordinaryPrunedMangoldtScore N bases := by
  have low := (ordinaryLowMarkCharge_add_refund_le positive bases lowColumnPrice lowActive lowRefund).trans lowBudget
  rw [ordinaryPrunedMangoldtScore_eq_low_high_columns positive bases]
  unfold ordinaryPrunedHighMarkPayment at high
  linarith only [root, low, high]

#print axioms omittedSwitchedPrimes_subset_ordinaryLow
#print axioms ordinaryLowMarkCharge_add_refund_le
#print axioms sampleOmittedRefund_le_of_principal_columns
#print axioms ordinaryPrunedMangoldtScore_ge_refunded_columns

end
end UnifiedSievePilot
