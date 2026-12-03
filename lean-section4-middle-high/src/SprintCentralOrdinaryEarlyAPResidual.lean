import SprintCentralOrdinaryEarlyAPScale
import SprintTailDistributionEachBlock

namespace UnifiedSievePilot

open Real

noncomputable section

private theorem centralEarlyAPResidual_secondary {length : ℝ} (lower : 90 ≤ length) :
    (exp (0.477 * length) + 1) * tailDistributionSecondaryUnit length ≤
      1000 * length^2 * exp (0.57075 * length) := by
  let cutoff := exp ((3 / 32 : ℝ) * length)
  let cap := exp (0.477 * length)
  have lengthOne : 1 ≤ length := by linarith only [lower]
  have lengthNonnegative : 0 ≤ length := by linarith only [lower]
  have cutoffOne : 1 ≤ cutoff := by
    unfold cutoff
    simpa only [exp_zero] using exp_le_exp.mpr (show 0 ≤ (3 / 32 : ℝ) * length by positivity)
  have capOne : 1 ≤ cap := by
    unfold cap
    simpa only [exp_zero] using exp_le_exp.mpr (show 0 ≤ (0.477 : ℝ) * length by positivity)
  have cutoffBound : cutoff + 514 ≤ 515 * cutoff := by linarith only [cutoffOne]
  have squareOne : 1 ≤ length^2 := by
    nlinarith only [lengthOne, mul_nonneg (sub_nonneg.mpr lengthOne) lengthNonnegative]
  have squareCutoff : length^2 ≤ length^2 * cutoff :=
    le_mul_of_one_le_right (sq_nonneg length) cutoffOne
  have linearCutoff : cutoff * length ≤ length^2 * cutoff := by
    have lengthSquare : length ≤ length^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lengthOne) lengthNonnegative]
    calc
      _ = length * cutoff := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right lengthSquare (by positivity)
  have unitCutoff : 1 ≤ length^2 * cutoff := squareOne.trans squareCutoff
  have extra := mul_le_mul_of_nonneg_right cutoffBound (show 0 ≤ length / 4 by positivity)
  have bracket : tailDistributionSecondaryUnit length ≤ 500 * length^2 * cutoff := by
    change (5 / 2 : ℝ) * (2 + (4 / 5) * length^2 + (cutoff + 514) * length / 4) +
      (cutoff + 514) * length / 4 ≤ _
    rw [show (cutoff + 514) * length / 4 = (cutoff + 514) * (length / 4) by ring]
    nlinarith only [extra, squareCutoff, linearCutoff, unitCutoff]
  change (cap + 1) * tailDistributionSecondaryUnit length ≤ _
  calc
    _ ≤ (cap + 1) * (500 * length^2 * cutoff) := mul_le_mul_of_nonneg_left bracket (by positivity)
    _ ≤ (2 * cap) * (500 * length^2 * cutoff) :=
      mul_le_mul_of_nonneg_right (by linarith only [capOne]) (by positivity)
    _ = _ := by
      unfold cap cutoff
      rw [show (0.57075 : ℝ) * length = 0.477 * length + (3 / 32) * length by ring, exp_add]
      ring

private theorem centralEarlyAPResidual_untested {N : ℕ} (lower : 90 ≤ log (N : ℝ)) :
    (sqrt (N : ℝ) * ((centralEarlyTestedSlope : ℝ) * log (N : ℝ))) *
      (24 * exp ((21 / 80) * log (N : ℝ))) ≤
    12 * log (N : ℝ) * exp (0.7625 * log (N : ℝ)) := by
  let length := log (N : ℝ)
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr numberPositive
  have lengthPositive : 0 < length := by linarith only [lower]
  have sqrtEq : sqrt (N : ℝ) = exp (length / 2) := by
    rw [← log_sqrt castPositive.le, exp_log (sqrt_pos.mpr castPositive)]
  rw [sqrtEq]
  change exp (length / 2) * ((centralEarlyTestedSlope : ℝ) * length) *
    (24 * exp ((21 / 80) * length)) ≤ _
  calc
    _ = (24 * (centralEarlyTestedSlope : ℝ)) * length * exp (0.7625 * length) := by
      rw [show (0.7625 : ℝ) * length = length / 2 + (21 / 80) * length by ring, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num [centralEarlyTestedSlope]) lengthPositive.le) (exp_pos _).le

private theorem centralEarlyAPResidual_norm_monomial {N : ℕ} {raw coefficient rate : ℝ} (degree : ℕ)
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (coefficientNonnegative : 0 ≤ coefficient)
    (rawBound : raw ≤ coefficient * log (N : ℝ)^degree * exp (rate * log (N : ℝ))) :
    raw / sieveScale N ≤
      (6 * (3 / 32) * coefficient / 0.7397) * log (N : ℝ)^(degree + 1) *
        exp ((rate - 1) * log (N : ℝ)) := by
  let length := log (N : ℝ)
  let denominator := ((N : ℝ) / 6) * (0.7397 / ((3 / 32) * length))
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr numberPositive
  have lengthPositive : 0 < length := by linarith only [lower]
  have denominatorPositive : 0 < denominator := by unfold denominator; positivity
  refine ((div_le_div_of_nonneg_right rawBound (sieveScale_pos numberPositive).le).trans
    (div_le_div_of_nonneg_left (by positivity) denominatorPositive
      (centralOrdinaryEarly_scale_lower lower upper))).trans_eq ?_
  change coefficient * length^degree * exp (rate * length) / denominator =
    (6 * (3 / 32) * coefficient / 0.7397) * length^(degree + 1) * exp ((rate - 1) * length)
  unfold denominator
  rw [← exp_log castPositive]
  change coefficient * length^degree * exp (rate * length) / (exp length / 6 * (0.7397 / ((3 / 32) * length))) =
    (6 * (3 / 32) * coefficient / 0.7397) * length^(degree + 1) * exp ((rate - 1) * length)
  calc
    _ = (6 * (3 / 32) * coefficient / 0.7397) * length^(degree + 1) *
        (exp (rate * length) / exp length) := by
      rw [pow_succ]
      field_simp [lengthPositive.ne', (exp_pos length).ne']
      <;> ring
    _ = _ := by rw [← exp_sub]; congr 2; ring

private theorem centralEarlyAPResidual_decay {length rate : ℝ} {power : ℕ}
    (lower : 90 ≤ length) (rateLarge : 0.14 ≤ rate)
    (anchor : (power : ℝ) ≤ rate * 90) :
    exp (-rate * length) ≤ (1 / (2.718 : ℝ)^power) * exp (-0.14 * (length - 90)) := by
  have base : (2.718 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have powerBound : (2.718 : ℝ)^power ≤ exp (rate * 90) := by
    calc
      _ ≤ (exp 1)^power := pow_le_pow_left₀ (by norm_num) base _
      _ = exp (power : ℝ) := by rw [← exp_nat_mul]; simp
      _ ≤ _ := exp_le_exp.mpr anchor
  have inverse : exp (-(rate * 90)) ≤ 1 / (2.718 : ℝ)^power := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) powerBound
  have order : -rate * length ≤ -(rate * 90) + -0.14 * (length - 90) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr rateLarge) (sub_nonneg.mpr lower)]
  exact (exp_le_exp.mpr order).trans (by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right inverse (exp_pos _).le)

/-- The actual early terminal secondary term and the untested count fit
the separate decaying remainder in the certificate. -/
theorem centralEarlyAPResidual_normalized_le {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    let length := log (N : ℝ)
    (exp (0.477 * length) + 1) * tailDistributionSecondaryUnit length +
      (sqrt (N : ℝ) * ((centralEarlyTestedSlope : ℝ) * length)) * (24 * exp ((21 / 80) * length)) ≤
      (0.000746 * exp (-0.14 * (length - 90))) * sieveScale N := by
  intro length
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthNonnegative : 0 ≤ length := by linarith only [lower]
  let decay := exp (-0.14 * (length - 90))
  have terminal := centralEarlyAPResidual_norm_monomial (coefficient := 1000) (rate := 0.57075)
    2 lower upper (by norm_num)
    (centralEarlyAPResidual_secondary lower)
  have baseline := centralEarlyAPResidual_norm_monomial (coefficient := 12) (rate := 0.7625)
    1 lower upper (by norm_num)
    (by simpa only [pow_one] using centralEarlyAPResidual_untested lower)
  have terminalDecay : exp ((0.57075 - 1 : ℝ) * length) ≤ (1 / (2.718 : ℝ)^38) * decay := by
    rw [show (0.57075 - 1 : ℝ) = -0.42925 by norm_num]
    exact centralEarlyAPResidual_decay (power := 38) lower (by norm_num) (by norm_num)
  have baselineDecay : exp ((0.7625 - 1 : ℝ) * length) ≤ (1 / (2.718 : ℝ)^21) * decay := by
    rw [show (0.7625 - 1 : ℝ) = -0.2375 by norm_num]
    exact centralEarlyAPResidual_decay (power := 21) lower (by norm_num) (by norm_num)
  apply (div_le_iff₀ (sieveScale_pos numberPositive)).mp
  rw [add_div]
  refine (add_le_add terminal baseline).trans ?_
  change (6 * (3 / 32) * 1000 / 0.7397 : ℝ) * length^3 * exp ((0.57075 - 1) * length) +
    (6 * (3 / 32) * 12 / 0.7397 : ℝ) * length^2 * exp ((0.7625 - 1) * length) ≤ 0.000746 * decay
  calc
    _ ≤ (6 * (3 / 32) * 1000 / 0.7397 : ℝ) * (108 : ℝ)^3 * ((1 / (2.718 : ℝ)^38) * decay) +
        (6 * (3 / 32) * 12 / 0.7397 : ℝ) * (108 : ℝ)^2 * ((1 / (2.718 : ℝ)^21) * decay) := by
      gcongr
    _ ≤ _ := by
      have small : (6 * (3 / 32) * 1000 / 0.7397 : ℝ) * (108 : ℝ)^3 * (1 / (2.718 : ℝ)^38) +
        (6 * (3 / 32) * 12 / 0.7397 : ℝ) * (108 : ℝ)^2 * (1 / (2.718 : ℝ)^21) ≤ 0.000746 := by norm_num
      have decayNonnegative : 0 ≤ decay := (exp_pos _).le
      calc
        _ = ((6 * (3 / 32) * 1000 / 0.7397 : ℝ) * (108 : ℝ)^3 * (1 / (2.718 : ℝ)^38) +
              (6 * (3 / 32) * 12 / 0.7397 : ℝ) * (108 : ℝ)^2 * (1 / (2.718 : ℝ)^21)) * decay := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right small decayNonnegative

#print axioms centralEarlyAPResidual_normalized_le

end
end UnifiedSievePilot
