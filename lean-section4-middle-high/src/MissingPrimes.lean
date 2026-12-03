import SwitchedGeometry
import Mathlib.Data.Nat.Squarefree

open Real Finset
open scoped BigOperators Classical

namespace UnifiedSievePilot

noncomputable section

def omittedSwitchedPrimes (N : ℕ) (radius : ℝ) : Finset ℕ :=
  N.primeFactors.filter fun p =>
    exp ((3 / 32) * log (N : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ radius

theorem omittedSwitchedPrimes_card_le {N : ℕ} (positive : 0 < log (N : ℝ)) (radius : ℝ) :
    (omittedSwitchedPrimes N radius).card ≤ 10 := by
  let primes := omittedSwitchedPrimes N radius
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at positive)
  have factors : primes ⊆ N.primeFactors := filter_subset _ _
  have productLe : (∏ p ∈ primes, p) ≤ N :=
    Nat.le_of_dvd NPositive ((Finset.prod_dvd_prod_of_subset _ _ _ factors).trans
      (Nat.prod_primeFactors_dvd N))
  have primePositive (p : ℕ) (member : p ∈ primes) : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (factors member)).pos
  have productPositive : (0 : ℝ) < ∏ p ∈ primes, (p : ℝ) := prod_pos primePositive
  have logBound := log_le_log productPositive (show (∏ p ∈ primes, (p : ℝ)) ≤ N by
    rw [← Nat.cast_prod]
    exact_mod_cast productLe)
  rw [log_prod (fun p member => (primePositive p member).ne')] at logBound
  have countBound : (primes.card : ℝ) * ((3 / 32) * log (N : ℝ)) ≤ log (N : ℝ) := by
    calc
      _ = ∑ _p ∈ primes, (3 / 32) * log (N : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ primes, log (p : ℝ) := sum_le_sum (fun p member =>
        ((lt_log_iff_exp_lt (primePositive p member)).mpr (mem_filter.mp member).2.1).le)
      _ ≤ _ := logBound
  by_contra! tooMany
  change 10 < primes.card at tooMany
  have atLeastEleven : (11 : ℝ) ≤ primes.card := by
    exact_mod_cast (show 11 ≤ primes.card by omega)
  have scaled := mul_le_mul_of_nonneg_right atLeastEleven
    (show 0 ≤ (3 / 32 : ℝ) * log (N : ℝ) by positivity)
  linarith only [positive, scaled, countBound]

theorem omittedSwitchedPrimeMass_le {N : ℕ} (lower : 46.43 ≤ log (N : ℝ))
    (upper : log (N : ℝ) ≤ 46.67) (radius : ℝ) :
    0 ≤ ∑ p ∈ omittedSwitchedPrimes N radius, 1 / ((p : ℝ) - 1) ∧
      (∑ p ∈ omittedSwitchedPrimes N radius, 1 / ((p : ℝ) - 1)) < 5 / 27 := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith
  have count := omittedSwitchedPrimes_card_le lengthPositive radius
  have cut : (77 : ℝ) < exp ((3 / 32) * log (N : ℝ)) := by
    convert (switched_pilot_geometry lower upper).2.2.1 using 2 <;> ring
  have above (p : ℕ) (member : p ∈ omittedSwitchedPrimes N radius) : (77 : ℝ) < p :=
    cut.trans (mem_filter.mp member).2.1
  refine ⟨sum_nonneg (fun p member => div_nonneg zero_le_one (by linarith [above p member])), ?_⟩
  calc
    _ ≤ ∑ _p ∈ omittedSwitchedPrimes N radius, (1 : ℝ) / 76 :=
      sum_le_sum fun p member =>
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [above p member])
    _ = ((omittedSwitchedPrimes N radius).card : ℝ) * (1 / 76) := by simp [nsmul_eq_mul]
    _ ≤ (10 : ℝ) * (1 / 76) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by norm_num)
    _ < _ := by norm_num

/-- Paper's numerical rebate holds throughout the same range as its reciprocal mass bound. -/
theorem switchedRefund_arithmetic {s : ℝ} (nonnegative : 0 ≤ s) (small : s < 5 / 27) :
    (2 / 5) * s / (1 - s) ≤ s / 2 := by
  have denominator : 0 < 1 - s := by linarith
  apply (div_le_iff₀ denominator).mpr
  nlinarith only [mul_nonneg nonnegative (show 0 ≤ 1 / 5 - s by linarith)]

private theorem one_sub_sum_le_product {α : Type*} (primes : Finset α) (density : α → ℝ)
    (nonnegative : ∀ p ∈ primes, 0 ≤ density p) (atMostOne : ∀ p ∈ primes, density p ≤ 1) :
    1 - (∑ p ∈ primes, density p) ≤ ∏ p ∈ primes, (1 - density p) := by
  classical
  induction primes using Finset.induction_on with
  | empty => simp
  | insert p rest fresh inductionHypothesis =>
    have headNonnegative := nonnegative p (mem_insert_self _ _)
    have headAtMostOne := atMostOne p (mem_insert_self _ _)
    have tailNonnegative : 0 ≤ ∑ q ∈ rest, density q :=
      sum_nonneg fun _ member => nonnegative _ (mem_insert_of_mem member)
    have tail := inductionHypothesis (fun q member => nonnegative q (mem_insert_of_mem member))
      (fun q member => atMostOne q (mem_insert_of_mem member))
    rw [sum_insert fresh, prod_insert fresh]
    calc
      _ ≤ (1 - density p) * (1 - (∑ q ∈ rest, density q)) := by
        nlinarith only [mul_nonneg headNonnegative tailNonnegative]
      _ ≤ _ := mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr headAtMostOne)

/-- The product for the actual deleted primes costs at most the normalized
half-mark refund on the sample, whenever the base switch charge is at most 2/5. -/
theorem sample_compensatedCharge_le {N : ℕ} (lower : 46.43 ≤ log (N : ℝ))
    (upper : log (N : ℝ) ≤ 46.67) (radius : ℝ) {charge : ℝ}
    (chargeNonnegative : 0 ≤ charge) (chargeUpper : charge ≤ 2 / 5) :
    charge / (∏ p ∈ omittedSwitchedPrimes N radius, (1 - 1 / ((p : ℝ) - 1))) ≤
      charge + (∑ p ∈ omittedSwitchedPrimes N radius, 1 / ((p : ℝ) - 1)) / 2 := by
  let primes := omittedSwitchedPrimes N radius
  let mass := ∑ p ∈ primes, 1 / ((p : ℝ) - 1)
  obtain ⟨massNonnegative, massSmall⟩ := omittedSwitchedPrimeMass_le lower upper radius
  change 0 ≤ mass at massNonnegative
  change mass < 5 / 27 at massSmall
  have denominator : 0 < 1 - mass := by linarith
  have densityBounds (p : ℕ) (member : p ∈ primes) :
      0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 := by
    have cut : (77 : ℝ) < exp ((3 / 32) * log (N : ℝ)) := by
      convert (switched_pilot_geometry lower upper).2.2.1 using 2 <;> ring
    have above : (77 : ℝ) < p := cut.trans (mem_filter.mp member).2.1
    have positive : 0 < (p : ℝ) - 1 := by linarith
    exact ⟨div_nonneg zero_le_one positive.le, (div_le_one positive).2 (by linarith)⟩
  have productBound := one_sub_sum_le_product primes (fun p : ℕ => 1 / ((p : ℝ) - 1))
    (fun p member => (densityBounds p member).1) (fun p member => (densityBounds p member).2)
  have rebate := switchedRefund_arithmetic massNonnegative massSmall
  calc
    _ ≤ charge / (1 - mass) :=
      div_le_div_of_nonneg_left chargeNonnegative denominator productBound
    _ = charge + charge * mass / (1 - mass) := by field_simp; ring
    _ ≤ charge + ((2 / 5) * mass / (1 - mass)) :=
      add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right chargeUpper massNonnegative) denominator.le) _
    _ ≤ _ := add_le_add_right rebate _

#print axioms omittedSwitchedPrimes_card_le
#print axioms omittedSwitchedPrimeMass_le
#print axioms switchedRefund_arithmetic
#print axioms sample_compensatedCharge_le

end

end UnifiedSievePilot
