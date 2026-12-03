import SprintTailDistributionHarmonic
import SprintTailOrdinaryCutoffReciprocal
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real

noncomputable section

def sprintTailTerminalSingletonShape (effective length : ℝ) : ℝ :=
  2 * 1.058^2 / ((3 / 32) * length)^2 *
    (exp ((3 * (3 / 32) - effective) * length) +
      (1 / 2) * 1.058 / ((21 / 80) * length) * exp (((21 / 80) + 2 * (3 / 32) - effective) * length)) +
    24 * exp (((21 / 80) - effective) * length)

private theorem tailSingleton_cubic_decay {length rate : ℝ} (tail : 280 ≤ length)
    (rateLower : 0.02 ≤ rate) :
    length^3 * exp (-rate * length) ≤ (280 : ℝ)^3 * exp (-rate * 280) := by
  have slope : 1 / (280 : ℝ) + 2 / (280 - 0) ≤ rate :=
    (by norm_num : 1 / (280 : ℝ) + 2 / (280 - 0) ≤ 0.02).trans rateLower
  convert tail_shifted_square_cubic_decay_at_left (shift := 0) (rate := rate)
    (by norm_num) tail (by norm_num) slope using 1 <;> ring

private theorem tailSingleton_exp_le {argument : ℝ} (large : 52.5 ≤ argument) :
    exp (-argument) ≤ 0.000000000000001 := by
  have lower := sprintTailOrdinaryCutoffExp_large (logCutoff := 26.25) (by norm_num)
  have square := pow_le_pow_left₀ (by norm_num) lower 2
  have result : (10^15 : ℝ) ≤ exp 52.5 := by
    rw [show (52.5 : ℝ) = 26.25 + 26.25 by norm_num, exp_add, ← pow_two]
    exact (by norm_num : (10^15 : ℝ) ≤ (10^11)^2).trans square
  calc
    _ ≤ exp (-(52.5 : ℝ)) := exp_le_exp.mpr (neg_le_neg large)
    _ = 1 / exp 52.5 := by rw [exp_neg, one_div]
    _ ≤ 1 / (10^15 : ℝ) := one_div_le_one_div_of_le (by norm_num) result
    _ = _ := by norm_num

private theorem tailSingleton_midExp_le :
    exp (-(0.0485 : ℝ) * 280) ≤ 0.000004 := by
  have approximate := ordinaryRationalExp_sound (argument := 25 / 2) (scale := 16) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have check : (250000 : ℚ) ≤ (ordinaryRationalExp (25 / 2) 16 12).1 := by decide +kernel
  have directed := ((Rat.cast_le (K := ℝ)).mpr check).trans approximate.1
  norm_num at directed
  calc
    _ ≤ exp (-(25 / 2 : ℝ)) := exp_le_exp.mpr (by norm_num)
    _ = 1 / exp (25 / 2) := by rw [exp_neg, one_div]
    _ ≤ 1 / 250000 := one_div_le_one_div_of_le (by norm_num) directed
    _ = _ := by norm_num

set_option maxHeartbeats 1100000 in
/-- Uniform large-range charge for singleton blocks and the blocks with no
last tested prime, including the factor eight in the latter bound. -/
theorem sprintTailTerminal_singleton_weighted_le {length effective volume : ℝ}
    (tail : 280 ≤ length) (effectiveNN : 0 ≤ effective) (effectiveUpper : effective ≤ 0.476)
    (volumeLower : 0.7397 ≤ volume) :
    (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))) *
      length^3 * exp (-(1 / 2 - effective - 0.0015) * length) *
        sprintTailTerminalSingletonShape effective length ≤ 0.001 := by
  let coefficient := 1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))
  let rate := 1 / 2 - effective - 0.0015
  have volumePositive : 0 < volume := by linarith only [volumeLower]
  have lengthPositive : 0 < length := by linarith only [tail]
  have coefficientNN : 0 ≤ coefficient := by unfold coefficient; positivity
  have coefficientUpper : coefficient ≤ 0.25 := by
    have expUpper : exp (-0.0015 * 108) ≤ 1 :=
      exp_le_one_iff.mpr (by norm_num)
    have ratio := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 15 * (3 / 32) by norm_num)
      (show (0 : ℝ) < 0.7397 by norm_num) volumeLower
    have first := mul_le_mul_of_nonneg_right ratio (show (0 : ℝ) ≤ 50 / 193 by norm_num)
    have second := mul_le_mul first effectiveUpper effectiveNN (by norm_num)
    have third := mul_le_mul second expUpper (exp_pos _).le (by norm_num)
    exact (mul_le_mul_of_nonneg_left third (show (0 : ℝ) ≤ 1.06 by norm_num)).trans (by norm_num)
  have firstExp : exp (-rate * length) * exp ((3 * (3 / 32) - effective) * length) =
      exp (-0.21725 * length) := by rw [← exp_add]; congr 1; unfold rate; ring
  have secondExp : exp (-rate * length) *
      exp (((21 / 80) + 2 * (3 / 32) - effective) * length) =
      exp (-0.0485 * length) := by rw [← exp_add]; congr 1; unfold rate; ring
  have thirdExp : exp (-rate * length) * exp (((21 / 80) - effective) * length) =
      exp (-0.236 * length) := by rw [← exp_add]; congr 1; unfold rate; ring
  have first : length * exp (-0.21725 * length) ≤ 280 * 0.000000000000001 := by
    have cubic := tailSingleton_cubic_decay tail (show 0.02 ≤ (0.21725 : ℝ) by norm_num)
    have polynomial : length ≤ (1 / (280 : ℝ)^2) * length^3 := by
      have square := pow_le_pow_left₀ (show (0 : ℝ) ≤ 280 by norm_num) tail 2
      have scaled := mul_le_mul_of_nonneg_right square lengthPositive.le
      calc
        _ ≤ length^3 / 280^2 :=
          (le_div_iff₀ (by norm_num)).mpr (by nlinarith only [scaled])
        _ = _ := by ring
    have endpoint := tailSingleton_exp_le (argument := 0.21725 * 280) (by norm_num)
    calc
      _ ≤ ((1 / (280 : ℝ)^2) * length^3) * exp (-0.21725 * length) :=
        mul_le_mul_of_nonneg_right polynomial (exp_pos _).le
      _ = (1 / (280 : ℝ)^2) * (length^3 * exp (-0.21725 * length)) := by ring
      _ ≤ (1 / (280 : ℝ)^2) * ((280 : ℝ)^3 * exp (-0.21725 * 280)) :=
        mul_le_mul_of_nonneg_left cubic (by norm_num)
      _ = 280 * exp (-0.21725 * 280) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using endpoint) (by norm_num)
  have second : exp (-0.0485 * length) ≤ 0.000004 :=
    (exp_le_exp.mpr (by linarith only [tail])).trans tailSingleton_midExp_le
  have third : length^3 * exp (-0.236 * length) ≤ (280 : ℝ)^3 * 0.000000000000001 := by
    have cubic := tailSingleton_cubic_decay tail (show 0.02 ≤ (0.236 : ℝ) by norm_num)
    have endpoint := tailSingleton_exp_le (argument := 0.236 * 280) (by norm_num)
    exact cubic.trans (mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using endpoint) (by norm_num))
  have price :
      (2 * 1.058^2 / (3 / 32)^2 : ℝ) * (length * exp (-0.21725 * length)) +
      (1.058^3 / ((3 / 32)^2 * (21 / 80))) * exp (-0.0485 * length) +
      24 * (length^3 * exp (-0.236 * length)) ≤ 0.004 := by
    have hOne := mul_le_mul_of_nonneg_left first
      (show (0 : ℝ) ≤ 2 * 1.058^2 / (3 / 32)^2 by norm_num)
    have hTwo := mul_le_mul_of_nonneg_left second
      (show (0 : ℝ) ≤ 1.058^3 / ((3 / 32)^2 * (21 / 80)) by norm_num)
    have hThree := mul_le_mul_of_nonneg_left third (show (0 : ℝ) ≤ 24 by norm_num)
    exact (add_le_add (add_le_add hOne hTwo) hThree).trans (by norm_num)
  change coefficient * length^3 * exp (-rate * length) * sprintTailTerminalSingletonShape effective length ≤ _
  calc
    _ = coefficient *
        ((2 * 1.058^2 / (3 / 32)^2 : ℝ) * (length * exp (-0.21725 * length)) +
          (1.058^3 / ((3 / 32)^2 * (21 / 80))) * exp (-0.0485 * length) +
          24 * (length^3 * exp (-0.236 * length))) := by
      unfold sprintTailTerminalSingletonShape
      rw [← firstExp, ← secondExp, ← thirdExp]
      field_simp [lengthPositive.ne']
    _ ≤ coefficient * 0.004 := mul_le_mul_of_nonneg_left price coefficientNN
    _ ≤ _ := (mul_le_mul_of_nonneg_right coefficientUpper (by norm_num)).trans (by norm_num)

#print axioms sprintTailTerminal_singleton_weighted_le

end

end UnifiedSievePilot
