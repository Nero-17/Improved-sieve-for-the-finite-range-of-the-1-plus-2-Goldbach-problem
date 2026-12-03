import ChenSections.MiddleRevisedCentralFrequencyHead
import ChenSections.MiddleRevisedCentralFrequencyLowSum

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

private theorem inv_sqrt_le_of_sq_le {value lower : ℝ} (positive : 0 < lower)
    (square : lower ^ 2 ≤ value) : (sqrt value)⁻¹ ≤ lower⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le positive (le_sqrt_of_sq_le square)

/-- The actual normalized head weights satisfy the low-conductor inverse
square-root estimate of the frozen row. -/
theorem commonFrequency_head_invSqrt_moment_lt (N : ℕ) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      commonFrequencyHeadWeight N selected / sqrt (commonFrequencyHeadModulus selected : ℝ)) < 0.229 := by
  have powerset : upperSwitchSelbergHeadPrimes.powerset =
      ({∅, {3}, {5}, {7}, {3, 5}, {3, 7}, {5, 7}, {3, 5, 7}} : Finset (Finset ℕ)) := by decide
  have rootThree : (sqrt (3 : ℝ))⁻¹ ≤ (1.732 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have rootFive : (sqrt (5 : ℝ))⁻¹ ≤ (2.236 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have rootSeven : (sqrt (7 : ℝ))⁻¹ ≤ (2.645 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have rootFifteen : (sqrt (15 : ℝ))⁻¹ ≤ (3.872 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have rootTwentyOne : (sqrt (21 : ℝ))⁻¹ ≤ (4.582 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have rootThirtyFive : (sqrt (35 : ℝ))⁻¹ ≤ (5.916 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have rootHundredFive : (sqrt (105 : ℝ))⁻¹ ≤ (10.246 : ℝ)⁻¹ := inv_sqrt_le_of_sq_le (by norm_num) (by norm_num)
  rw [powerset]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  by_cases three : 3 ∣ N <;> by_cases five : 5 ∣ N <;> by_cases seven : 7 ∣ N <;>
    norm_num [commonFrequencyHeadWeight, commonFrequencyHeadModulus, upperSwitchSelbergHeadPrimes,
      upperSwitchSelbergSurvival, three, five, seven, Finset.sum_insert, Finset.prod_insert] <;>
    simp only [div_eq_mul_inv] <;>
    linarith only [rootThree, rootFive, rootSeven, rootFifteen, rootTwentyOne, rootThirtyFive, rootHundredFive]

/-- The count averaged over the three local head measures. -/
theorem commonFrequency_lowConductorHeadMass_le {L : ℝ} (N : ℕ) (lengthLower : 90 ≤ L) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      commonFrequencyHeadWeight N selected *
        commonFrequencyLowConductorMass N L (commonFrequencyHeadModulus selected)) ≤
      0.229 * (0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel L) *
        commonFrequencyCut L * sqrt (upperSwitchSelbergLevel L)) := by
  have levelPositive : 0 < upperSwitchSelbergLevel L := exp_pos _
  have harmonicNonnegative : 0 ≤ commonFrequencyHarmonicUpper (upperSwitchSelbergLevel L) :=
    zero_le_one.trans (commonFrequency_harmonicUpper_ge_one
      ((by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lengthLower)))
  have cutNonnegative : 0 ≤ commonFrequencyCut L := by unfold commonFrequencyCut; positivity
  let scale := 0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel L) *
        commonFrequencyCut L * sqrt (upperSwitchSelbergLevel L)
  have scaleNonnegative : 0 ≤ scale := by unfold scale; positivity
  calc
    _ ≤ ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        commonFrequencyHeadWeight N selected *
          (scale / sqrt (commonFrequencyHeadModulus selected : ℝ)) := by
      apply sum_le_sum
      intro selected member
      apply mul_le_mul_of_nonneg_left _ (commonFrequency_head_weight_nonneg N selected)
      have count := (commonFrequency_lowConductorMass_lt N lengthLower
        (commonFrequency_head_modulus_dvd member)).le
      rw [sqrt_div levelPositive.le] at count
      exact count.trans_eq (by unfold scale; ring)
    _ = scale * ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        commonFrequencyHeadWeight N selected / sqrt (commonFrequencyHeadModulus selected : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ scale * 0.229 :=
      mul_le_mul_of_nonneg_left (commonFrequency_head_invSqrt_moment_lt N).le scaleNonnegative
    _ = _ := by unfold scale; ring

#print axioms commonFrequency_head_invSqrt_moment_lt
#print axioms commonFrequency_lowConductorHeadMass_le

end

end ChenSections.MiddleRevised
