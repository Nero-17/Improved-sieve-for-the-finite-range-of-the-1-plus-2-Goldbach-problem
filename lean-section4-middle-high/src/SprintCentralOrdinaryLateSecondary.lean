import SprintCentralOrdinaryLateNormalization
import SprintTailTerminalCombinedPrice

namespace UnifiedSievePilot

open Real ChenSections

noncomputable section

def centralOrdinaryLateBaseline (N : ℕ) : ℝ :=
  24 * sqrt (N : ℝ) * (centralOrdinaryLateEffective * log (N : ℝ)) * exp ((21 / 80) * log (N : ℝ))

private theorem centralLate_weighted_exponential_le [GeneralizedRiemannHypothesis] {N : ℕ}
    {raw constant rate : ℝ} (degree : ℕ) (lower : 108 ≤ log (N : ℝ)) (nonnegative : 0 ≤ constant)
    (rawBound : raw ≤ constant * log (N : ℝ) ^ degree * exp (rate * log (N : ℝ))) :
    log (N : ℝ) * exp (0.0007 * (log (N : ℝ) - 108)) * (raw / sieveScale N) ≤
      (6 * (3 / 32) * constant / 0.7397) * log (N : ℝ) ^ (degree + 2) *
        exp (-(1 - rate - 0.0007) * log (N : ℝ)) := by
  let length := log (N : ℝ)
  let denominator := ((N : ℝ) / 6) * (0.7397 / ((3 / 32) * length))
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have lengthPositive : 0 < length := by linarith only [lower]
  have denomPositive : 0 < denominator := by unfold denominator; positivity
  have divided := (div_le_div_of_nonneg_right rawBound (sieveScale_pos positive).le).trans
    (div_le_div_of_nonneg_left (by positivity) denomPositive (centralOrdinaryLate_scale_lower lower))
  refine (mul_le_mul_of_nonneg_left divided (by positivity)).trans ?_
  change length * exp (0.0007 * (length - 108)) *
    (constant * length ^ degree * exp (rate * length) / denominator) ≤ _
  unfold denominator
  rw [← exp_log castPositive]
  simp only [log_exp]
  have identity : length * exp (0.0007 * (length - 108)) *
      (constant * length ^ degree * exp (rate * length) / (exp length / 6 * (0.7397 / ((3 / 32) * length)))) =
      (6 * (3 / 32) * constant / 0.7397) * length ^ (degree + 2) *
        (exp (0.0007 * (length - 108)) * exp (rate * length) / exp length) := by
    rw [pow_add, pow_two]
    field_simp [lengthPositive.ne', (exp_pos length).ne']
    <;> ring
  change length * exp (0.0007 * (length - 108)) *
    (constant * length ^ degree * exp (rate * length) / (exp length / 6 * (0.7397 / ((3 / 32) * length)))) ≤ _
  rw [identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← exp_add, ← exp_sub]
  exact exp_le_exp.mpr (by dsimp only [length]; ring_nf; linarith)

private theorem centralLate_exp_decay {length rate : ℝ} {power : ℕ}
    (bound : (power : ℝ) ≤ rate * length) :
    exp (-rate * length) ≤ 1 / (2.718 : ℝ) ^ power := by
  have base : (2.718 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have powBound : (2.718 : ℝ)^power ≤ exp (rate * length) := by
    calc
      _ ≤ (exp 1)^power := pow_le_pow_left₀ (by norm_num) base _
      _ = exp (power : ℝ) := by rw [← exp_nat_mul]; simp
      _ ≤ _ := exp_le_exp.mpr bound
  rw [neg_mul, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) powBound

private theorem centralLate_baseline_raw_le {N : ℕ} (lower : 108 ≤ log (N : ℝ)) :
    centralOrdinaryLateBaseline N ≤ 12 * log (N : ℝ) * exp (0.7625 * log (N : ℝ)) := by
  let length := log (N : ℝ)
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have lengthPositive : 0 < length := by linarith only [lower]
  have sqrtEq : sqrt (N : ℝ) = exp (length / 2) := by
    rw [← log_sqrt castPositive.le, exp_log (sqrt_pos.mpr castPositive)]
  unfold centralOrdinaryLateBaseline
  rw [sqrtEq]
  change 24 * exp (length / 2) * (centralOrdinaryLateEffective * length) * exp ((21 / 80) * length) ≤ _
  calc
    _ = (24 * centralOrdinaryLateEffective) * length * exp (0.7625 * length) := by
      rw [show (0.7625 : ℝ) * length = length / 2 + (21 / 80) * length by ring, exp_add]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num [centralOrdinaryLateEffective]) lengthPositive.le) (exp_pos _).le

private theorem centralLate_terminal_raw_le {length : ℝ} (lower : 108 ≤ length) :
    sprintTailTerminalSecondaryPrice length ≤ 1000 * length^2 * exp (0.56975 * length) := by
  let cutoff := exp ((3 / 32 : ℝ) * length)
  let cap := exp (0.476 * length)
  have lengthOne : 1 ≤ length := by linarith only [lower]
  have lengthNonnegative : 0 ≤ length := by linarith only [lower]
  have cutoffOne : 1 ≤ cutoff := by
    unfold cutoff
    simpa only [exp_zero] using exp_le_exp.mpr (show 0 ≤ (3 / 32 : ℝ) * length by positivity)
  have capOne : 1 ≤ cap := by
    unfold cap
    simpa only [exp_zero] using exp_le_exp.mpr (show 0 ≤ (0.476 : ℝ) * length by positivity)
  have cutoffBound : cutoff + 514 ≤ 515 * cutoff := by linarith only [cutoffOne]
  have squareOne : 1 ≤ length^2 := by nlinarith only [lengthOne, mul_nonneg (sub_nonneg.mpr lengthOne) lengthNonnegative]
  have squareCutoff : length^2 ≤ length^2 * cutoff :=
    le_mul_of_one_le_right (sq_nonneg length) cutoffOne
  have linearCutoff : cutoff * length ≤ length^2 * cutoff := by
    have lengthSquare : length ≤ length^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr lengthOne) lengthNonnegative]
    calc
      _ = length * cutoff := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right lengthSquare (by positivity)
  have unitCutoff : 1 ≤ length^2 * cutoff := squareOne.trans squareCutoff
  have extra := mul_le_mul_of_nonneg_right cutoffBound (show 0 ≤ length / 4 by positivity)
  have bracket : (5 / 2 : ℝ) * (2 + (4 / 5) * length^2 + (cutoff + 514) * length / 4) +
      (cutoff + 514) * length / 4 ≤ 500 * length^2 * cutoff := by
    rw [show (cutoff + 514) * length / 4 = (cutoff + 514) * (length / 4) by ring]
    nlinarith only [extra, squareCutoff, linearCutoff, unitCutoff]
  unfold sprintTailTerminalSecondaryPrice
  change (cap + 1) * ((5 / 2 : ℝ) * (2 + (4 / 5) * length^2 + (cutoff + 514) * length / 4) +
      (cutoff + 514) * length / 4) ≤ _
  calc
    _ ≤ (cap + 1) * (500 * length^2 * cutoff) := mul_le_mul_of_nonneg_left bracket (by positivity)
    _ ≤ (2 * cap) * (500 * length^2 * cutoff) := mul_le_mul_of_nonneg_right (by linarith only [capOne]) (by positivity)
    _ = _ := by
      unfold cap cutoff
      rw [show (0.56975 : ℝ) * length = 0.476 * length + (3 / 32) * length by ring, exp_add]
      ring

theorem centralOrdinaryLate_secondary_normalized_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285) :
    log (N : ℝ) * exp (0.0007 * (log (N : ℝ) - 108)) *
      ((centralOrdinaryLateBaseline N + sprintTailTerminalSecondaryPrice (log (N : ℝ))) / sieveScale N) ≤ 0.004 := by
  let length := log (N : ℝ)
  have lengthNonnegative : 0 ≤ length := by linarith only [lower]
  have baseline := centralLate_weighted_exponential_le (constant := 12) (rate := 0.7625) 1 lower (by norm_num)
    (by simpa only [pow_one] using centralLate_baseline_raw_le lower)
  have terminal := centralLate_weighted_exponential_le (constant := 1000) (rate := 0.56975) 2 lower
    (by norm_num) (centralLate_terminal_raw_le lower)
  have smallBase :
      (6 * (3 / 32) * 12 / 0.7397 : ℝ) * length^3 * exp (-(1 - 0.7625 - 0.0007) * length) ≤ 0.0035 := by
    have expBound := centralLate_exp_decay (power := 25) (rate := 1 - 0.7625 - 0.0007)
      (by linarith only [lower] : ((25 : ℕ) : ℝ) ≤ (1 - 0.7625 - 0.0007) * length)
    calc
      _ ≤ (6 * (3 / 32) * 12 / 0.7397 : ℝ) * (285 : ℝ)^3 * (1 / (2.718 : ℝ)^25) := by
        gcongr
      _ ≤ _ := by norm_num
  have smallTerminal :
      (6 * (3 / 32) * 1000 / 0.7397 : ℝ) * length^4 * exp (-(1 - 0.56975 - 0.0007) * length) ≤ 0.000001 := by
    have expBound := centralLate_exp_decay (power := 46) (rate := 1 - 0.56975 - 0.0007)
      (by linarith only [lower] : ((46 : ℕ) : ℝ) ≤ (1 - 0.56975 - 0.0007) * length)
    calc
      _ ≤ (6 * (3 / 32) * 1000 / 0.7397 : ℝ) * (285 : ℝ)^4 * (1 / (2.718 : ℝ)^46) := by
        gcongr
      _ ≤ _ := by norm_num
  rw [add_div, mul_add]
  exact (add_le_add (baseline.trans smallBase) (terminal.trans smallTerminal)).trans (by norm_num)

#print axioms centralOrdinaryLate_secondary_normalized_le

end

end UnifiedSievePilot
