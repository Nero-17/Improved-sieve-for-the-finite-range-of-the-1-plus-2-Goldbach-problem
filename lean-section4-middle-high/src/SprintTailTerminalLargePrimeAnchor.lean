import SprintTailDistributionHarmonic
import SprintTailOrdinaryCutoffReciprocal
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real Finset

noncomputable section

def sprintTailTerminalLargePrimeShape (length : ℝ) : ℝ :=
  exp (-0.1 * 0.19375 * length) + exp (-0.19375 * length) +
    (1.25506 / (0.9 * 0.19375 * length) + 1.058 / (2 * (3 / 32) * length)) *
      (cosh (1.547 + log (length / 280)) - 1)

private theorem tailLargePrimeAnchor_expBounds :
    (4.69 : ℝ) ≤ exp 1.547 ∧ exp 1.547 ≤ 4.7 := by
  have bound := ordinaryRationalExp_sound (argument := 1547 / 1000) (scale := 2) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have left : (469 / 100 : ℚ) ≤ (ordinaryRationalExp (1547 / 1000) 2 12).1 := by decide +kernel
  have right : (ordinaryRationalExp (1547 / 1000) 2 12).2 ≤ (47 / 10 : ℚ) := by decide +kernel
  have lo := ((Rat.cast_le (K := ℝ)).mpr left).trans bound.1
  have hi := bound.2.trans ((Rat.cast_le (K := ℝ)).mpr right)
  norm_num at lo hi ⊢
  exact ⟨lo,hi⟩

private theorem tailLargePrimeAnchor_shape_le :
    sprintTailTerminalLargePrimeShape 280 ≤
      0.00442 + 0.000001 + (1.25506 / (0.9 * 0.19375 * 280) + 1.058 / (2 * (3 / 32) * 280)) * 1.457 := by
  have approx := ordinaryRationalExp_sound (argument := 217 / 40) (scale := 8) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have left : (453 / 2 : ℚ) ≤ (ordinaryRationalExp (217 / 40) 8 12).1 := by decide +kernel
  have expLower := ((Rat.cast_le (K := ℝ)).mpr left).trans approx.1
  norm_num at expLower
  have first : exp (-0.1 * 0.19375 * 280) ≤ 0.00442 := by
    norm_num only [show (-0.1 * 0.19375 * 280 : ℝ) = -5.425 by norm_num]
    rw [exp_neg, ← one_div]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) expLower).trans (by norm_num)
  have second : exp (-0.19375 * 280) ≤ 0.000001 := by
    rw [show (-0.19375 * 280 : ℝ) = -(54.25 : ℝ) by norm_num, exp_neg, ← one_div]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (sprintTailOrdinaryCutoffExp_large (logCutoff := 54.25) (by norm_num))).trans (by norm_num)
  have coshUpper : cosh 1.547 - 1 ≤ 1.457 := by
    rw [cosh_eq, exp_neg, ← one_div]
    have inverse := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) < 4.69 by norm_num) tailLargePrimeAnchor_expBounds.1
    linarith only [inverse, tailLargePrimeAnchor_expBounds.2]
  unfold sprintTailTerminalLargePrimeShape
  rw [show (280 / 280 : ℝ) = 1 by norm_num, log_one, add_zero]
  exact add_le_add (add_le_add first second) (mul_le_mul_of_nonneg_left coshUpper (by norm_num))

private theorem tailLargePrimeAnchor_cubic_decay {length rate : ℝ}
    (tail : 280 ≤ length) (rateLower : 0.0225 ≤ rate) :
    length^3 * exp (-rate * length) ≤ (280 : ℝ)^3 * exp (-rate * 280) := by
  have slope : 1 / (280 : ℝ) + 2 / (280 - 0) ≤ rate :=
    (by norm_num : 1 / (280 : ℝ) + 2 / (280 - 0) ≤ 0.0225).trans rateLower
  convert tail_shifted_square_cubic_decay_at_left (shift := 0) (rate := rate)
    (by norm_num) tail (by norm_num) slope using 1 <;> ring

set_option maxHeartbeats 1100000 in
private theorem tailLargePrimeAnchor_shape_decay {length rate : ℝ} (tail : 280 ≤ length)
    (rateLower : 0.0225 ≤ rate) :
    length^3 * exp (-rate * length) * sprintTailTerminalLargePrimeShape length ≤
      (280 : ℝ)^3 * exp (-rate * 280) * sprintTailTerminalLargePrimeShape 280 := by
  let kappa := exp 1.547 / 280
  let shift := 1 / kappa
  let angular : ℝ := 1.25506 / (0.9 * 0.19375) + 1.058 / (2 * (3 / 32))
  have lengthPositive : 0 < length := by linarith only [tail]
  have kappaPositive : 0 < kappa := by unfold kappa; positivity
  have shiftBound : shift ≤ 70 := by
    have lower : (4 : ℝ) ≤ exp 1.547 := (by norm_num : (4 : ℝ) ≤ 4.69).trans tailLargePrimeAnchor_expBounds.1
    have identity : shift = 280 / exp 1.547 := by
      unfold shift kappa
      field_simp [exp_ne_zero]
    rw [identity]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [lower])
  have shiftBelow : shift < 280 := by linarith only [shiftBound]
  have slope : 1 / (280 : ℝ) + 2 / (280 - shift) ≤ rate := by
    have denominator : (210 : ℝ) ≤ 280 - shift := by linarith only [shiftBound]
    have rational := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) < 210 by norm_num) denominator
    linarith only [rational, rateLower]
  have ratio (point : ℝ) (positive : 0 < point) :
      1.547 + log (point / 280) = log (kappa * point) := by
    unfold kappa
    rw [show exp 1.547 / 280 * point = exp 1.547 * (point / 280) by ring,
      log_mul (exp_pos _).ne' (div_pos positive (by norm_num)).ne', log_exp]
  have harmonic (point : ℝ) (positive : 0 < point) :
      point^3 * exp (-rate * point) *
        ((1.25506 / (0.9 * 0.19375 * point) + 1.058 / (2 * (3 / 32) * point)) *
          (cosh (1.547 + log (point / 280)) - 1)) =
      (angular * kappa / 2) * ((point * (point - shift)^2) * exp (-rate * point)) := by
    rw [ratio point positive]
    have identity := tail_cosh_log_shift_square positive kappaPositive
    have inverse : (1 : ℝ) / (kappa * point) = shift / point := by unfold shift; rw [div_div]
    rw [inverse, show 1 - shift / point = (point - shift) / point by field_simp [positive.ne']] at identity
    have rearrange :
        (1.25506 / (0.9 * 0.19375 * point) + 1.058 / (2 * (3 / 32) * point)) =
          angular / point := by unfold angular; ring
    rw [rearrange, show angular / point * (cosh (log (kappa * point)) - 1) =
      angular * ((cosh (log (kappa * point)) - 1) / point) by ring, identity]
    field_simp [positive.ne']
  have harmonicDecay := mul_le_mul_of_nonneg_left
    (tail_shifted_square_cubic_decay_at_left (by norm_num) tail shiftBelow slope)
    (show 0 ≤ angular * kappa / 2 by unfold angular; positivity)
  have ordinary := tailLargePrimeAnchor_cubic_decay tail rateLower
  have first : length^3 * exp (-rate * length) * exp (-0.1 * 0.19375 * length) ≤
      (280 : ℝ)^3 * exp (-rate * 280) * exp (-0.1 * 0.19375 * 280) := by
    exact mul_le_mul ordinary (exp_le_exp.mpr (by linarith only [tail])) (exp_pos _).le (by positivity)
  have second : length^3 * exp (-rate * length) * exp (-0.19375 * length) ≤
      (280 : ℝ)^3 * exp (-rate * 280) * exp (-0.19375 * 280) := by
    exact mul_le_mul ordinary (exp_le_exp.mpr (by linarith only [tail])) (exp_pos _).le (by positivity)
  rw [← harmonic length lengthPositive, ← harmonic 280 (by norm_num)] at harmonicDecay
  unfold sprintTailTerminalLargePrimeShape
  simp only [mul_add]
  exact add_le_add (add_le_add first second) harmonicDecay

set_option maxHeartbeats 800000 in
/-- Directed large-last-prime count charge in the paper's weighted units,
including the enlarged conductor coefficient and the uniform W bound. -/
theorem sprintTailTerminal_largePrime_weighted_le {length effective volume weight : ℝ}
    (tail : 280 ≤ length) (effectiveNN : 0 ≤ effective) (effectiveUpper : effective ≤ 0.476)
    (volumeLower : 0.7397 ≤ volume) (weightNN : 0 ≤ weight) (weightUpper : weight ≤ 0.000162) :
    (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))) *
      length^3 * exp (-(1 / 2 - effective - 0.0015) * length) *
      (weight * sprintTailTerminalLargePrimeShape length) ≤ 0.099 := by
  let rate := 1 / 2 - effective - 0.0015
  let coefficient := 1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))
  have volumePositive : 0 < volume := by linarith only [volumeLower]
  have rateLower : 0.0225 ≤ rate := by unfold rate; linarith only [effectiveUpper]
  have coefficientNN : 0 ≤ coefficient := by unfold coefficient; positivity
  have exponential : exp (-0.0015 * 108) ≤ 0.851 := by
    have lower := sum_le_exp_of_nonneg (x := (0.162 : ℝ)) (by norm_num) 3
    norm_num [sum_range_succ, Nat.factorial] at lower
    rw [show (-0.0015 * 108 : ℝ) = -(81 / 500 : ℝ) by norm_num, exp_neg, ← one_div]
    exact (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num) lower).trans
      (show (1 : ℝ) / (587561 / 500000) ≤ 0.851 by norm_num)
  have coefficientUpper : coefficient ≤ 0.212 := by
    have ratio := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 15 * (3 / 32) by norm_num)
      (show (0 : ℝ) < 0.7397 by norm_num) volumeLower
    have first := mul_le_mul_of_nonneg_right ratio (show (0 : ℝ) ≤ (50 / 193) by norm_num)
    have second := mul_le_mul first effectiveUpper effectiveNN (by norm_num)
    have third := mul_le_mul second exponential (exp_pos _).le (by norm_num)
    exact (mul_le_mul_of_nonneg_left third (show (0 : ℝ) ≤ 1.06 by norm_num)).trans (by norm_num)
  have highExp : exp (-rate * 280) ≤ 0.001838 := by
    have approximation := ordinaryRationalExp_sound (argument := 63 / 10) (scale := 8) (terms := 12)
      (by norm_num) (by norm_num) (by decide) (by decide)
    have check : (5443 / 10 : ℚ) ≤ (ordinaryRationalExp (63 / 10) 8 12).1 := by decide +kernel
    have directed := ((Rat.cast_le (K := ℝ)).mpr check).trans approximation.1
    norm_num at directed
    have comparison := exp_le_exp.mpr (show -rate * 280 ≤ -(63 / 10 : ℝ) by linarith only [rateLower])
    refine comparison.trans ?_
    rw [exp_neg, ← one_div]
    exact (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num) directed).trans
      (show (1 : ℝ) / (5443 / 10) ≤ 0.001838 by norm_num)
  have shapeNN : 0 ≤ sprintTailTerminalLargePrimeShape 280 := by
    unfold sprintTailTerminalLargePrimeShape
    rw [show (280 / 280 : ℝ) = 1 by norm_num, log_one, add_zero]
    have coshLower : 0 ≤ cosh 1.547 - 1 := by
      rw [cosh_eq, exp_neg, ← one_div]
      have identity : (exp 1.547 + 1 / exp 1.547) / 2 - 1 =
          (exp 1.547 - 1)^2 / (2 * exp 1.547) := by
        field_simp [exp_ne_zero] <;> ring
      rw [identity]
      positivity
    exact add_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)
      (mul_nonneg (by norm_num) coshLower)
  change coefficient * length^3 * exp (-rate * length) * (weight * sprintTailTerminalLargePrimeShape length) ≤ _
  calc
    _ = (coefficient * weight) *
        (length^3 * exp (-rate * length) * sprintTailTerminalLargePrimeShape length) := by ring
    _ ≤ (coefficient * weight) *
        ((280 : ℝ)^3 * exp (-rate * 280) * sprintTailTerminalLargePrimeShape 280) :=
      mul_le_mul_of_nonneg_left (tailLargePrimeAnchor_shape_decay tail rateLower) (mul_nonneg coefficientNN weightNN)
    _ ≤ _ := by
      have product := mul_le_mul coefficientUpper weightUpper weightNN (by norm_num)
      have scalar := mul_le_mul (mul_le_mul_of_nonneg_left highExp (by norm_num : (0 : ℝ) ≤ 280^3))
        tailLargePrimeAnchor_shape_le shapeNN (by norm_num)
      exact (mul_le_mul product scalar (by positivity) (by norm_num)).trans (by norm_num)

#print axioms sprintTailTerminal_largePrime_weighted_le

end

end UnifiedSievePilot
