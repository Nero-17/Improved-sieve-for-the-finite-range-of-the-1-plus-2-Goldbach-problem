import SprintTailTerminalSmallPrimeDecay
import SprintTailOrdinaryCutoffReciprocal

namespace UnifiedSievePilot

open Real Finset

noncomputable section

private theorem tailSmallPrime_exp_neg_le {argument anchor lower upper : ℝ}
    (argumentLarge : anchor ≤ argument) (positive : 0 < lower)
    (certified : lower ≤ exp anchor) (rounded : 1 / lower ≤ upper) :
    exp (-argument) ≤ upper := by
  calc
    _ ≤ exp (-anchor) := exp_le_exp.mpr (neg_le_neg argumentLarge)
    _ = 1 / exp anchor := by rw [exp_neg, one_div]
    _ ≤ 1 / lower := one_div_le_one_div_of_le positive certified
    _ ≤ _ := rounded

private theorem tailSmallPrime_firstExp {effective : ℝ} (lower : 0.4756659 ≤ effective) :
    exp (-0.1 * (effective * 280 - 17)) ≤ 0.0000091 := by
  have approximate := ordinaryRationalExp_sound (argument := 1161 / 100) (scale := 16) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have check : (110000 : ℚ) ≤ (ordinaryRationalExp (1161 / 100) 16 12).1 := by decide +kernel
  have directed := ((Rat.cast_le (K := ℝ)).mpr check).trans approximate.1
  norm_num at directed
  rw [show -0.1 * (effective * 280 - 17) = -(0.1 * (effective * 280 - 17)) by ring]
  exact tailSmallPrime_exp_neg_le (by linarith only [lower]) (by norm_num) directed (by norm_num)

private theorem tailSmallPrime_lastExp {effective : ℝ} (lower : 0.4756659 ≤ effective) :
    exp (17 - ((effective - 21 / 80) / 3) * 280) ≤ 0.0554 := by
  have approximate := ordinaryRationalExp_sound (argument := 579 / 200) (scale := 4) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have check : (1807 / 100 : ℚ) ≤ (ordinaryRationalExp (579 / 200) 4 12).1 := by decide +kernel
  have directed := ((Rat.cast_le (K := ℝ)).mpr check).trans approximate.1
  norm_num at directed
  rw [show 17 - ((effective - 21 / 80) / 3) * 280 =
    -(((effective - 21 / 80) / 3) * 280 - 17) by ring]
  exact tailSmallPrime_exp_neg_le (by linarith only [lower]) (by norm_num) directed (by norm_num)

private def tailSmallPrimeShapeUpper : ℝ :=
  0.0000091 + 0.000001 + 0.03216 * 1.301 + 0.000001 +
    (1 / 2) * 1.058 * 0.0554 * (1 / ((21 / 80) * 280) + 2 / ((3 / 32) * 280))

private theorem tailSmallPrimeShape_at_anchor {effective : ℝ} (lower : 0.4756659 ≤ effective) :
    sprintTailTerminalSmallPrimeShape effective 280 ≤ tailSmallPrimeShapeUpper := by
  have second : exp (-(effective * 280 - 17)) ≤ 0.000001 :=
    tailSmallPrime_exp_neg_le (by linarith only [lower]) (by norm_num)
      (sprintTailOrdinaryCutoffExp_large (logCutoff := 26.25) (by norm_num)) (by norm_num)
  have fourth : exp ((3 * (3 / 32) - effective) * 280 + 17) ≤ 0.000001 := by
    rw [show (3 * (3 / 32) - effective) * 280 + 17 =
      -((effective - 3 * (3 / 32)) * 280 - 17) by ring]
    exact tailSmallPrime_exp_neg_le (by linarith only [lower]) (by norm_num)
      (sprintTailOrdinaryCutoffExp_large (logCutoff := 26.25) (by norm_num)) (by norm_num)
  have denominator : 0.9 * (0.4756659 * 280 - 17) ≤ 0.9 * (effective * 280 - 17) := by
    linarith only [lower]
  have firstFraction := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1.25506 by norm_num)
    (by norm_num) denominator
  have angular : 1.25506 / (0.9 * (effective * 280 - 17)) + 1.058 / (2 * (3 / 32) * 280) ≤ 0.03216 := by
    linarith only [firstFraction]
  have remainder := tailSmallPrimeAnchor_remainder
  have middle := mul_le_mul angular remainder.2.1 (show 0 ≤ sprintTailCoshRemainder 2.264 by
    linarith only [remainder.1]) (by norm_num)
  have fifth := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tailSmallPrime_lastExp lower) (show (0 : ℝ) ≤ (1 / 2) * 1.058 by norm_num))
    (show (0 : ℝ) ≤ 1 / ((21 / 80) * 280) + 2 / ((3 / 32) * 280) by norm_num)
  unfold sprintTailTerminalSmallPrimeShape tailSmallPrimeShapeUpper
  rw [show (280 / 280 : ℝ) = 1 by norm_num, log_one, add_zero]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (tailSmallPrime_firstExp lower) second) middle) fourth) fifth

private theorem tailSmallPrime_commonCoefficient_le {effective volume : ℝ}
    (effectiveNN : 0 ≤ effective) (upper : effective ≤ 0.475666) (volumeLower : 0.7397 ≤ volume) :
    1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108)) ≤ 0.2114 := by
  have exponential : exp (-0.0015 * 108) ≤ 0.851 := by
    have approximation := sum_le_exp_of_nonneg (x := (0.162 : ℝ)) (by norm_num) 3
    norm_num [sum_range_succ, Nat.factorial] at approximation
    rw [show (-0.0015 * 108 : ℝ) = -(81 / 500 : ℝ) by norm_num]
    exact tailSmallPrime_exp_neg_le le_rfl (by norm_num) approximation (by norm_num)
  have ratio := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 15 * (3 / 32) by norm_num)
    (show (0 : ℝ) < 0.7397 by norm_num) volumeLower
  have first := mul_le_mul_of_nonneg_right ratio (show (0 : ℝ) ≤ (50 / 193) by norm_num)
  have second := mul_le_mul first upper effectiveNN (by norm_num)
  have third := mul_le_mul second exponential (exp_pos _).le (by norm_num)
  exact (mul_le_mul_of_nonneg_left third (show (0 : ℝ) ≤ 1.06 by norm_num)).trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- Directed weighted contribution from the finite last-prime groups. -/
theorem sprintTailTerminal_smallPrime_weighted_le {length effective volume weight : ℝ}
    (tail : 280 ≤ length) (effectiveLower : 0.4756659 ≤ effective) (effectiveUpper : effective ≤ 0.475666)
    (volumeLower : 0.7397 ≤ volume) (weightNN : 0 ≤ weight) (weightUpper : weight ≤ 0.003104) :
    (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))) *
      length^3 * exp (-(1 / 2 - effective - 0.0015) * length) *
      (weight * sprintTailTerminalSmallPrimeShape effective length) ≤ 1.079 := by
  let rate := 1 / 2 - effective - 0.0015
  let coefficient := 1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))
  have effectiveNN : 0 ≤ effective := by linarith only [effectiveLower]
  have volumePositive : 0 < volume := by linarith only [volumeLower]
  have rateLower : 0.0228 ≤ rate := by unfold rate; linarith only [effectiveUpper]
  have coefficientNN : 0 ≤ coefficient := by unfold coefficient; positivity
  have coefficientUpper := tailSmallPrime_commonCoefficient_le effectiveNN effectiveUpper volumeLower
  have highExp : exp (-rate * 280) ≤ 0.001674 := by
    have approximate := ordinaryRationalExp_sound (argument := 6393 / 1000) (scale := 8) (terms := 12)
      (by norm_num) (by norm_num) (by decide) (by decide)
    have check : (5976 / 10 : ℚ) ≤ (ordinaryRationalExp (6393 / 1000) 8 12).1 := by decide +kernel
    have directed := ((Rat.cast_le (K := ℝ)).mpr check).trans approximate.1
    norm_num at directed
    rw [show -rate * 280 = -(rate * 280) by ring]
    exact tailSmallPrime_exp_neg_le (by unfold rate; linarith only [effectiveUpper])
      (by norm_num) directed (by norm_num)
  have shapeNN : 0 ≤ sprintTailTerminalSmallPrimeShape effective 280 := by
    have cutoffPositive : 0 < effective * 280 - 17 := by linarith only [effectiveLower]
    have remainderNN : 0 ≤ sprintTailCoshRemainder 2.264 :=
      (sprintTailCoshRemainder_pos (by norm_num)).le
    unfold sprintTailTerminalSmallPrimeShape
    rw [show (280 / 280 : ℝ) = 1 by norm_num, log_one, add_zero]
    positivity
  change coefficient * length^3 * exp (-rate * length) *
    (weight * sprintTailTerminalSmallPrimeShape effective length) ≤ _
  calc
    _ = (coefficient * weight) *
        (length^3 * exp (-rate * length) * sprintTailTerminalSmallPrimeShape effective length) := by ring
    _ ≤ (coefficient * weight) *
        ((280 : ℝ)^3 * exp (-rate * 280) * sprintTailTerminalSmallPrimeShape effective 280) :=
      mul_le_mul_of_nonneg_left (sprintTailTerminal_smallPrime_shape_decay tail effectiveLower rateLower)
        (mul_nonneg coefficientNN weightNN)
    _ ≤ _ := by
      have product := mul_le_mul coefficientUpper weightUpper weightNN (by norm_num)
      have scalar := mul_le_mul (mul_le_mul_of_nonneg_left highExp (by norm_num : (0 : ℝ) ≤ 280^3))
        (tailSmallPrimeShape_at_anchor effectiveLower) shapeNN (by norm_num)
      exact (mul_le_mul product scalar (by positivity) (by norm_num)).trans (by norm_num [tailSmallPrimeShapeUpper])

#print axioms sprintTailTerminal_smallPrime_weighted_le

end

end UnifiedSievePilot
