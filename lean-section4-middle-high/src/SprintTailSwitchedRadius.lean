import Mathlib.Tactic
import OrdinaryDirectedExp
import SwitchedGeometry

namespace UnifiedSievePilot

noncomputable section

def sprintSwitchedRadiusFactor : ℝ := 19.91 / (19.91 - 0.004229848)

private theorem sprintSwitched_exp_five_lower : (148.41315 : ℝ) ≤ Real.exp 5 := by
  have enclosure := ordinaryRationalExp_sound (argument := (5 : ℚ))
    (scale := 8) (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lower := enclosure.1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower ⊢
  linarith only [lower]

/-- The log loss of the manuscript's smooth R015 radius after the freeze at 90. -/
theorem sprintSwitched_logRadiusLoss_le {length : ℝ} (lengthLower : 90 ≤ length) :
    Real.log ((49 / 30 + Real.exp ((length - 75) / 3)) /
      (1 + Real.exp ((length - 75) / 3))) ≤ 0.004229848 := by
  have anchor := sprintSwitched_exp_five_lower.trans
    (Real.exp_le_exp.mpr (show (5 : ℝ) ≤ (length - 75) / 3 by linarith))
  have positive : 0 < 1 + Real.exp ((length - 75) / 3) := by positivity
  have ratio : (49 / 30 + Real.exp ((length - 75) / 3)) /
      (1 + Real.exp ((length - 75) / 3)) ≤ 1 + (19 / 30) / (1 + 148.41315 : ℝ) := by
    apply (div_le_iff₀ positive).2
    linarith only [anchor]
  have taylor := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.004229848 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at taylor
  have next : 1 + (19 / 30) / (1 + 148.41315 : ℝ) ≤ Real.exp 0.004229848 := by
    linarith only [taylor]
  exact (Real.log_le_log (by positivity) (ratio.trans next)).trans_eq (Real.log_exp _)

/-- A logarithmic radius loss increases one inverse Selberg normalizer by
at most the factor used in the R015 radius-change estimate. -/
theorem sprintSwitched_normalizerRatio_le {denominator loss : ℝ}
    (denominatorLower : 19.91 ≤ denominator) (lossUpper : loss ≤ 0.004229848) :
    denominator / (denominator - loss) ≤ sprintSwitchedRadiusFactor := by
  have positive : 0 < denominator - loss := by linarith
  have coefficient : 19.91 * loss ≤ 0.004229848 * denominator :=
    calc
      _ ≤ 19.91 * 0.004229848 := mul_le_mul_of_nonneg_left lossUpper (by norm_num)
      _ = 0.004229848 * 19.91 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left denominatorLower (by norm_num)
  unfold sprintSwitchedRadiusFactor
  apply (div_le_div_iff₀ positive (by norm_num)).2
  nlinarith only [coefficient]

theorem sprintSwitched_actualRadiusLog (length : ℝ) :
    Real.log (switchedRadius length) = 0.2375 * length - 4 -
      Real.log ((49 / 30 + Real.exp ((length - 75) / 3)) /
        (1 + Real.exp ((length - 75) / 3))) := by
  have onePositive : 0 < 1 + Real.exp ((length - 75) / 3) := by positivity
  have ratioPositive : 0 < 49 / 30 + Real.exp ((length - 75) / 3) := by positivity
  unfold switchedRadius
  rw [Real.log_mul (Real.exp_pos _).ne' (div_pos onePositive ratioPositive).ne',
    Real.log_exp, Real.log_div onePositive.ne' ratioPositive.ne',
    Real.log_div ratioPositive.ne' onePositive.ne']
  ring

theorem sprintSwitched_actualRadiusLog_tail {length : ℝ} (lengthLower : 280 ≤ length) :
    17.375 ≤ Real.log (switchedRadius length) := by
  rw [sprintSwitched_actualRadiusLog]
  have freeze : 90 ≤ length := by linarith only [lengthLower]
  linarith only [lengthLower, sprintSwitched_logRadiusLoss_le freeze]

/-- Every divisor admitted by the moving radius fits in the old radius. -/
theorem sprintSwitched_actualRadius_le_old (length : ℝ) :
    switchedRadius length ≤ Real.exp (-4 + 19 * length / 80) := by
  unfold switchedRadius
  have denominatorPositive : (0 : ℝ) < 49 / 30 + Real.exp ((length - 75) / 3) := by positivity
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  apply (div_le_one denominatorPositive).2
  linarith

/-- The same comparison applies to the actual moving radius in the sieve. -/
theorem sprintSwitched_actualNormalizerRatio_le {length : ℝ} (lengthLower : 90 ≤ length) :
    (0.2375 * length - 1.465) / (Real.log (switchedRadius length) + 2.535) ≤
      sprintSwitchedRadiusFactor := by
  have radiusLog : Real.log (switchedRadius length) + 2.535 =
      0.2375 * length - 1.465 -
        Real.log ((49 / 30 + Real.exp ((length - 75) / 3)) /
          (1 + Real.exp ((length - 75) / 3))) := by
    rw [sprintSwitched_actualRadiusLog]
    ring
  rw [radiusLog]
  exact sprintSwitched_normalizerRatio_le (by linarith only [lengthLower])
    (sprintSwitched_logRadiusLoss_le lengthLower)

/-- Pay for the radius change by multiplying the principal term once and
the combined nonprincipal terms twice by the inverse normalizer factor. -/
theorem sprintSwitched_radiusAllowance {principal spectrum : ℝ}
    (totalUpper : principal + spectrum ≤ 0.208379628530)
    (spectrumUpper : spectrum ≤ 0.009883) :
    sprintSwitchedRadiusFactor * principal + sprintSwitchedRadiusFactor ^ 2 * spectrum ≤
      principal + spectrum + 0.000046381 := by
  have principalPayment := mul_le_mul_of_nonneg_left totalUpper
    (show 0 ≤ sprintSwitchedRadiusFactor - 1 by norm_num [sprintSwitchedRadiusFactor])
  have spectrumPayment := mul_le_mul_of_nonneg_left spectrumUpper
    (show 0 ≤ sprintSwitchedRadiusFactor ^ 2 - sprintSwitchedRadiusFactor by
      norm_num [sprintSwitchedRadiusFactor])
  have allowance : (sprintSwitchedRadiusFactor - 1) * 0.208379628530 +
      (sprintSwitchedRadiusFactor ^ 2 - sprintSwitchedRadiusFactor) * 0.009883 ≤ 0.000046381 := by
    norm_num [sprintSwitchedRadiusFactor]
  have payment := (add_le_add principalPayment spectrumPayment).trans allowance
  nlinarith only [payment]

#print axioms sprintSwitched_normalizerRatio_le
#print axioms sprintSwitched_radiusAllowance
#print axioms sprintSwitched_logRadiusLoss_le
#print axioms sprintSwitched_actualNormalizerRatio_le
#print axioms sprintSwitched_actualRadiusLog_tail
#print axioms sprintSwitched_actualRadius_le_old

end

end UnifiedSievePilot
