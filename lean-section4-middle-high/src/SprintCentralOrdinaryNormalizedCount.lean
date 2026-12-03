import SprintCentralOrdinaryRankCounts
import SprintCentralOrdinaryTheta
import SprintTailDistributionAngularCompare

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

noncomputable section

def centralOrdinaryLogCountPrice (level : ℝ) : ℝ :=
  3 / (4 * level) + 1 / (4 * (level - 4))

theorem centralOrdinary_logCountPrice_nonnegative {level : ℝ} (large : 4 < level) :
    0 ≤ centralOrdinaryLogCountPrice level := by
  unfold centralOrdinaryLogCountPrice
  exact add_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by norm_num) (by linarith))

theorem centralOrdinary_logCountPrice_antitone {left right : ℝ} (large : 4 < left)
    (ordered : left ≤ right) :
    centralOrdinaryLogCountPrice right ≤ centralOrdinaryLogCountPrice left := by
  unfold centralOrdinaryLogCountPrice
  exact add_le_add
    (div_le_div_of_nonneg_left (by norm_num) (by linarith only [large]) (mul_le_mul_of_nonneg_left ordered (by norm_num)))
    (div_le_div_of_nonneg_left (by norm_num) (by linarith only [large])
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ordered _) (by norm_num)))

theorem centralOrdinary_logCountPrice_eq {level : ℝ} (large : 4 < level) :
    centralOrdinaryLogCountPrice level = 1 / level * (1 + 1 / (level - 4)) := by
  unfold centralOrdinaryLogCountPrice
  field_simp [show level ≠ 0 by linarith, show level - 4 ≠ 0 by linarith]
  <;> ring

theorem centralOrdinary_normalized_count_of_bounds
    {unmarkedCount markedCount cutoff height level residualMass : ℝ}
    (cutoffPositive : 0 < cutoff) (levelLarge : 4 < level)
    (levelBound : level ≤ log cutoff) (massNonnegative : 0 ≤ residualMass)
    (unmarkedRaw : unmarkedCount ≤ sqrt cutoff + 1.02 * cutoff * residualMass *
      centralOrdinaryLogCountPrice (log cutoff))
    (markedRaw : markedCount ≤ cutoff / log height * residualMass) :
    (unmarkedCount + markedCount / 2) / cutoff ≤
      exp (-level / 2) +
        (1.02 * centralOrdinaryLogCountPrice level + 1 / (2 * log height)) * residualMass := by
  have unmarked : unmarkedCount / cutoff ≤
      exp (-level / 2) + 1.02 * centralOrdinaryLogCountPrice level * residualMass := by
    have comparison := div_le_div_of_nonneg_right unmarkedRaw cutoffPositive.le
    change _ ≤ (sqrt cutoff + 1.02 * cutoff * residualMass * centralOrdinaryLogCountPrice (log cutoff)) / cutoff at comparison
    rw [show (sqrt cutoff + 1.02 * cutoff * residualMass * centralOrdinaryLogCountPrice (log cutoff)) / cutoff =
        sqrt cutoff / cutoff + 1.02 * centralOrdinaryLogCountPrice (log cutoff) * residualMass by
          field_simp [cutoffPositive.ne'] <;> ring] at comparison
    have rootRatio : sqrt cutoff / cutoff = exp (-log cutoff / 2) := by
      rw [sqrt_eq_rpow, rpow_def_of_pos cutoffPositive, div_eq_mul_inv,
        show cutoff⁻¹ = exp (-log cutoff) by rw [exp_neg, exp_log cutoffPositive], ← exp_add]
      congr 1
      ring
    rw [rootRatio] at comparison
    exact comparison.trans (add_le_add (exp_le_exp.mpr (by linarith only [levelBound]))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (centralOrdinary_logCountPrice_antitone levelLarge levelBound) (by norm_num))
        massNonnegative))
  have marked : markedCount / 2 / cutoff ≤
      (1 / (2 * log height)) * residualMass := by
    have comparison := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right markedRaw (by norm_num : (0 : ℝ) ≤ 2))
      cutoffPositive.le
    change _ ≤ (cutoff / log height * residualMass) / 2 / cutoff at comparison
    refine comparison.trans_eq ?_
    field_simp [cutoffPositive.ne']
    <;> ring
  rw [add_div]
  calc
    _ ≤ (exp (-level / 2) + 1.02 * centralOrdinaryLogCountPrice level * residualMass) +
        (1 / (2 * log height)) * residualMass := add_le_add unmarked marked
    _ = _ := by ring

theorem centralOrdinary_primeLogSumBound [GeneralizedRiemannHypothesis] (primes : Finset ℕ)
  (allPrime : ∀ p ∈ primes, p.Prime) (threshold : ℝ) (nonnegative : 0 ≤ threshold) :
    (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ 1.02 * threshold := by
  have subset : primes.filter (fun p : ℕ => (p : ℝ) ≤ threshold) ⊆
      (Finset.Icc 0 ⌊threshold⌋₊).filter Nat.Prime := by
    intro p member
    obtain ⟨inside, below⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor below⟩, allPrime p inside⟩
  have compared := sum_le_sum_of_subset_of_nonneg subset (f := fun p : ℕ => log (p : ℝ)) (fun p member _ =>
    log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp member).2.one_le))
  rw [← Chebyshev.theta_eq_sum_Icc threshold] at compared
  exact compared.trans (centralOrdinary_theta_bound nonnegative)

theorem centralOrdinary_normalized_product_count [GeneralizedRiemannHypothesis]
    (primes exterior : Finset ℕ)
    {minPairs : ℕ} {cutoff height level : ℝ}
    (cutoffPositive : 0 < cutoff) (levelLarge : 4 < level) (levelBound : level ≤ log cutoff)
    (heightLarge : 4500 ≤ height)
    (allPrime : ∀ p ∈ primes, p.Prime)
    (allMarks : ∀ p ∈ exterior, p.Prime ∧ height < (p : ℝ)) :
    (((tailOddProducts primes cutoff minPairs).card : ℝ) +
        ((tailMarkedEvenProducts primes exterior cutoff minPairs).card : ℝ) / 2) / cutoff ≤
      exp (-level / 2) +
        (1.02 * centralOrdinaryLogCountPrice level + 1 / (2 * log height)) *
          (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) := by
  let residualMass : ℝ := ∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))
  have massNonnegative : 0 ≤ residualMass := sum_nonneg (fun _ _ => by positivity)
  have unmarkedRaw := centralOdd_products_count primes (minPairs := minPairs)
    (levelLarge.trans_le levelBound) cutoffPositive allPrime (centralOrdinary_primeLogSumBound primes allPrime)
  have markedRaw := centralMarked_even_products_count primes exterior (minPairs := minPairs)
    heightLarge cutoffPositive.le (fun p hp => (allPrime p hp).one_le) allMarks
  exact centralOrdinary_normalized_count_of_bounds cutoffPositive levelLarge levelBound massNonnegative
    unmarkedRaw markedRaw
#print axioms centralOrdinary_normalized_product_count

end
end UnifiedSievePilot


