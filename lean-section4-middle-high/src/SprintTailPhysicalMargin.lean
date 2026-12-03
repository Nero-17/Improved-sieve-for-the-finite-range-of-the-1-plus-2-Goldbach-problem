import SprintTailHistoricalAssembly
import SprintTailOrdinaryPhysicalAssembly

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical

noncomputable section

set_option linter.concreteInstances false
set_option maxRecDepth 4096

private theorem sprintTail_normalized_margin_at_paper_fee {length distributionError : ℝ}
    (tail : 280 ≤ length)
    (weighted : length * exp (0.0015 * (length - 108)) * distributionError ≤ 1.214) :
    (3 / 10000 : ℝ) < 0.199464 - distributionError -
      (sprintTailPreviousSwitch length + 0.00000004) := by
  let denominator := length * exp (0.0015 * (length - 108))
  have lengthPositive : 0 < length := by linarith only [tail]
  have exponential : (9 / 7 : ℝ) ≤ exp (0.0015 * (length - 108)) := by
    calc
      _ ≤ sprintTailTaylor 0.258 := by norm_num [sprintTailTaylor]
      _ ≤ exp 0.258 := sprintTailTaylor_le_exp (by norm_num)
      _ ≤ _ := exp_le_exp.mpr (by linarith only [tail])
  have denominatorLower : 360 ≤ denominator := by
    have product := mul_le_mul tail exponential (by norm_num) lengthPositive.le
    unfold denominator
    linarith only [product]
  have positive : 0 < denominator := by linarith only [denominatorLower]
  let surplus := (0.100 : ℝ) / denominator
  have shift : denominator * surplus = 0.100 := by unfold surplus; field_simp [positive.ne']
  have price : surplus ≤ 0.000278 := by
    unfold surplus
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) denominatorLower).trans (by norm_num)
  have normalized : denominator * (distributionError - surplus) ≤ 1.114 := by
    change denominator * distributionError ≤ 1.214 at weighted
    rw [mul_sub, shift]
    linarith only [weighted]
  have previous := sprintTailPreviousHighBand_margin_normalized_relaxed tail normalized
  linarith only [previous, price]

/-- The late interval score margin from a weighted bound on the actual signed
Rosser distribution error. Both the switched score and the remaining ordinary
score components are evaluated at their physical definitions. -/
theorem sprintTail_range_margin_of_signed_distribution [GeneralizedRiemannHypothesis]
    (weightedDistribution : ∀ N : ℕ, Even N → 280 ≤ log (N : ℝ) → log (N : ℝ) ≤ 4600 →
      ∃ (bases : Finset ℕ) (distributionError : ℝ),
        (∀ p ∈ bases, p.Prime) ∧ bases.card ≤ 512 ∧
        log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * distributionError ≤ 1.214 ∧
        (let length := log (N : ℝ);
         let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊;
         -(distributionError * sieveScale N) ≤
           ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
             (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
               ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2)) :
    SprintRangeMargin 280 4600 := by
  intro N even tail upper
  obtain ⟨bases, price, prime, card, priceBound, distribution⟩ := weightedDistribution N even tail upper
  have ordinary := sprintTailOrdinary_actual_of_signed_distribution even tail bases prime card distribution
  have switched := sprintTailSwitched_actual_le tail
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  calc
    _ < (0.199464 - price - (sprintTailPreviousSwitch (log (N : ℝ)) + 0.00000004)) * sieveScale N :=
      mul_lt_mul_of_pos_right (sprintTail_normalized_margin_at_paper_fee tail priceBound) (sieveScale_pos positive)
    _ ≤ _ := by rw [sub_mul]; exact sub_le_sub ordinary switched

#print axioms sprintTail_range_margin_of_signed_distribution

end

end UnifiedSievePilot
