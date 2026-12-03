import OrdinaryDirectedExp
import PilotZetaHighTheta

namespace UnifiedSievePilot

open Real ChenSections

noncomputable section

private theorem primeCount_exp_lower {argument bound : ℚ} {scale : ℕ}
    (argumentNonnegative : 0 ≤ argument) (argumentLe : argument ≤ scale) (scalePositive : 0 < scale)
    (certificate : bound ≤ (ordinaryRationalExp argument scale 8).1) :
    (bound : ℝ) ≤ exp (argument : ℝ) :=
  (Rat.cast_le.mpr certificate).trans
    (ordinaryRationalExp_sound argumentNonnegative argumentLe scalePositive (by decide : 0 < (8 : ℕ))).1

private theorem primeCount_exp_upper {argument bound : ℚ} {scale : ℕ}
    (argumentNonnegative : 0 ≤ argument) (argumentLe : argument ≤ scale) (scalePositive : 0 < scale)
    (certificate : (ordinaryRationalExp argument scale 8).2 ≤ bound) :
    exp (argument : ℝ) ≤ (bound : ℝ) :=
  (ordinaryRationalExp_sound argumentNonnegative argumentLe scalePositive (by decide : 0 < (8 : ℕ))).2.trans
    (Rat.cast_le.mpr certificate)

theorem sprintTailPrimeCount_logTenMillion_ge : 16 ≤ log (10^7 : ℝ) := by
  have bound := primeCount_exp_upper (argument := 16) (bound := 10^7) (scale := 16)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  apply (le_log_iff_exp_le (by positivity)).mpr
  exact_mod_cast bound

private theorem logOneBillion_ge : 20 ≤ log (10^9 : ℝ) := by
  have bound := primeCount_exp_upper (argument := 20) (bound := 10^9) (scale := 20)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  exact (le_log_iff_exp_le (by positivity)).mpr (by exact_mod_cast bound)

private theorem logOneHundredBillion_ge : 25 ≤ log (10^11 : ℝ) := by
  have bound := primeCount_exp_upper (argument := 25) (bound := 10^11) (scale := 25)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  exact (le_log_iff_exp_le (by positivity)).mpr (by exact_mod_cast bound)

theorem sprintTailPrimeCount_logOneHundredBillion_le : log (10^11 : ℝ) ≤ 26 := by
  have bound := primeCount_exp_lower (argument := 26) (bound := 10^11) (scale := 26)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  exact (log_le_iff_le_exp (by positivity)).mpr (by exact_mod_cast bound)

private theorem logPower_expHalf_antitone {degree : ℕ} {left right : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) (pastPeak : ((degree : ℝ) * 2) ≤ left) :
    right ^ degree / exp (right / 2) ≤ left ^ degree / exp (left / 2) := by
  have ratioNonnegative : 0 ≤ right / left := div_nonneg (leftPositive.le.trans ordered) leftPositive.le
  have relativeNonnegative : 0 ≤ right / left - 1 :=
    sub_nonneg.mpr ((one_le_div leftPositive).mpr ordered)
  have linear : right / left ≤ exp (right / left - 1) := by
    linarith only [add_one_le_exp (right / left - 1)]
  have powerBound := pow_le_pow_left₀ ratioNonnegative linear degree
  rw [div_pow, ← exp_nat_mul] at powerBound
  have exponent : (degree : ℝ) * (right / left - 1) ≤ right / 2 - left / 2 := by
    calc
      _ ≤ (left / 2) * (right / left - 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [pastPeak]) relativeNonnegative
      _ = _ := by field_simp [leftPositive.ne']
  have bound : right ^ degree / left ^ degree ≤ exp (right / 2) / exp (left / 2) := by
    rw [← exp_sub]
    exact powerBound.trans (exp_le_exp.mpr exponent)
  have crossed := (div_le_div_iff₀ (pow_pos leftPositive degree) (exp_pos (left / 2))).mp bound
  exact (div_le_div_iff₀ (exp_pos _) (exp_pos _)).mpr (by simpa only [mul_comm] using crossed)

/-- The factor `x / log(x)^2` increases from the positive logarithmic range used here. -/
theorem sprintTailPrimeCount_logSquare_ratio_mono {left right : ℝ} (leftPositive : 0 < left)
    (largeLog : 4 ≤ log left) (ordered : left ≤ right) :
    left / log left ^ 2 ≤ right / log right ^ 2 := by
  have rightPositive := leftPositive.trans_le ordered
  have logOrder := log_le_log leftPositive ordered
  have grow := logPower_expHalf_antitone (degree := 2) (left := 2 * log left) (right := 2 * log right)
    (by linarith only [largeLog]) (by linarith only [logOrder]) (by norm_num; linarith only [largeLog])
  rw [show 2 * log right / 2 = log right by ring, show 2 * log left / 2 = log left by ring,
    exp_log rightPositive, exp_log leftPositive] at grow
  have crossed := (div_le_div_iff₀ rightPositive leftPositive).mp grow
  apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith only [largeLog]))
    (sq_pos_of_pos (by linarith only [largeLog, logOrder]))).mpr
  nlinarith only [crossed]

private theorem theta_defect_le_sqrt_log_sq [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10^9 ≤ x) : Chebyshev.theta x - x ≤ sqrt x * log x ^ 2 / 24 := by
  have logarithm := logOneBillion_ge.trans (log_le_log (by positivity : 0 < (10^9 : ℝ)) lower)
  have leading : log x ^ 2 / (8 * π) ≤ log x ^ 2 / 24 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [pi_gt_three])
  have bracket : log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64 ≤ log x ^ 2 / 24 := by
    linarith only [leading, logarithm]
  have psi := (abs_le.mp (PilotZetaSmoothing.pilot_explicit_psi_at_least_one_billion x lower)).2
  have bound := mul_le_mul_of_nonneg_left bracket (sqrt_nonneg x)
  rw [← mul_div_assoc] at bound
  linarith only [psi, Chebyshev.theta_le_psi x, bound]

private theorem sqrt_eq_exp_half_log {x : ℝ} (positive : 0 < x) :
    sqrt x = exp (log x / 2) := by
  rw [← log_sqrt positive.le, exp_log (sqrt_pos.mpr positive)]

theorem sprintTailPrimeCount_theta_coarse [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10^7 ≤ x) : Chebyshev.theta x ≤ 1.001 * x := by
  have positive : 0 < x := (by positivity : 0 < (10^7 : ℝ)).trans_le lower
  rcases le_or_gt x (10^9) with finite | analytic
  · have signed := (MiddleRevised.pilot_theta_signed_to_one_billion
      ((by norm_num : (2500000 : ℝ) ≤ 10^7).trans lower) finite).1
    linarith only [signed, positive]
  have logarithm := logOneBillion_ge.trans (log_le_log (by positivity : 0 < (10^9 : ℝ)) analytic.le)
  have anchorRaw := primeCount_exp_lower (argument := 10) (bound := 17000) (scale := 10)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  have anchorExp : (17000 : ℝ) ≤ exp 10 := by exact_mod_cast anchorRaw
  have rate : log x ^ 2 / exp (log x / 2) ≤ 0.024 := by
    apply (logPower_expHalf_antitone (degree := 2) (left := 20) (by norm_num) logarithm (by norm_num)).trans
    apply (div_le_iff₀ (exp_pos _)).mpr
    norm_num
    linarith only [anchorExp]
  rw [← sqrt_eq_exp_half_log positive] at rate
  have scale := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sqrt_pos.mpr positive)).mp rate) (sqrt_nonneg x)
  rw [mul_assoc, mul_self_sqrt positive.le] at scale
  nlinarith only [theta_defect_le_sqrt_log_sq analytic.le, scale]

theorem sprintTailPrimeCount_theta_endpoint [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10^11 ≤ x) : Chebyshev.theta x ≤ x + 0.005 * x / log x := by
  have positive : 0 < x := (by positivity : 0 < (10^11 : ℝ)).trans_le lower
  have logarithm := logOneHundredBillion_ge.trans (log_le_log (by positivity : 0 < (10^11 : ℝ)) lower)
  have logPositive : 0 < log x := by linarith only [logarithm]
  have anchorRaw := primeCount_exp_lower (argument := 25 / 2) (bound := 200000) (scale := 13)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  have anchorExp : (200000 : ℝ) ≤ exp (25 / 2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using anchorRaw
  have rate : log x ^ 3 / exp (log x / 2) ≤ 0.12 := by
    apply (logPower_expHalf_antitone (degree := 3) (left := 25) (by norm_num) logarithm (by norm_num)).trans
    apply (div_le_iff₀ (exp_pos _)).mpr
    norm_num
    linarith only [anchorExp]
  rw [← sqrt_eq_exp_half_log positive] at rate
  have scale := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sqrt_pos.mpr positive)).mp rate) (sqrt_nonneg x)
  rw [mul_assoc, mul_self_sqrt positive.le] at scale
  have defect := mul_le_mul_of_nonneg_right
    (theta_defect_le_sqrt_log_sq ((by norm_num : (10^9 : ℝ) ≤ 10^11).trans lower)) logPositive.le
  have scaled : (Chebyshev.theta x - x) * log x ≤ 0.005 * x := by nlinarith only [defect, scale]
  have normalized := (le_div_iff₀ logPositive).mpr scaled
  linarith only [normalized]

#print axioms sprintTailPrimeCount_theta_coarse
#print axioms sprintTailPrimeCount_theta_endpoint

end

end UnifiedSievePilot
