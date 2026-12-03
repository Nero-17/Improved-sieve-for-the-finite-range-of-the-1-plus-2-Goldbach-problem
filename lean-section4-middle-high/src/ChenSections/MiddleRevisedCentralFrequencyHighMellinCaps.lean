import ChenSections.MiddleRevisedCentralFrequencyHighMellin
import ChenSections.MiddleRevisedCentralSelbergPhysical
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Real LowerRowProof SectionFour.Directed

noncomputable section

/-- The conductor logarithm in the integrated high-column majorant. -/
def commonFrequencyHighLogMoment (length : ℝ) : ℝ := log (105 * upperSwitchSelbergLevel length ^ 2) + log 9.44

private theorem commonFrequency_log_rational_le {input upper : ℚ}
    (valid : (logRational input).valid = true) (rounded : (logRational input).hi ≤ upper) :
    log (input : ℝ) ≤ (upper : ℝ) := (logRational input).sound valid |>.2.trans (Rat.cast_le.mpr rounded)

theorem commonFrequency_high_logMoment_le (length : ℝ) :
    commonFrequencyHighLogMoment length ≤ 4.655 + 2 * (19 / 80 * length - 4) + 2.246 := by
  have log105 : log 105 ≤ (4.655 : ℝ) := by
    simpa using commonFrequency_log_rational_le (input := 105) (upper := 4.655) (by decide +kernel) (by decide +kernel)
  have log944 : log 9.44 ≤ (2.246 : ℝ) := by
    simpa using commonFrequency_log_rational_le (input := 9.44) (upper := 2.246) (by decide +kernel) (by decide +kernel)
  have levelPos : 0 < upperSwitchSelbergLevel length := exp_pos _
  unfold commonFrequencyHighLogMoment
  rw [log_mul (by norm_num) (pow_ne_zero 2 levelPos.ne'), log_pow, upperSwitchSelbergLevel, log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [log105, log944]

theorem commonFrequency_high_mellinFactor_ninety_le :
    (0.25457 / 4) * sqrt (1.33471 * 0.31306) * (2.173 + 0.3502 * commonFrequencyHighLogMoment 90) ≤
      0.6921829 := by
  have root : sqrt (1.33471 * 0.31306) ≤ (0.64641 : ℝ) := (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have moment : commonFrequencyHighLogMoment 90 ≤ 41.651 := (commonFrequency_high_logMoment_le 90).trans (by norm_num)
  have affine : 2.173 + 0.3502 * commonFrequencyHighLogMoment 90 ≤ (2.173 + 0.3502 * 41.651 : ℝ) := by
    linarith only [moment]
  have product := mul_le_mul (mul_le_mul_of_nonneg_left root (by norm_num : (0 : ℝ) ≤ 0.25457 / 4)) affine
    (show 0 ≤ 2.173 + 0.3502 * commonFrequencyHighLogMoment 90 by
      have positive : 0 ≤ commonFrequencyHighLogMoment 90 := by
        unfold commonFrequencyHighLogMoment upperSwitchSelbergLevel
        rw [log_mul (by norm_num) (pow_ne_zero 2 (exp_pos _).ne'), log_pow, log_exp]
        positivity
      positivity)
    (by norm_num : (0 : ℝ) ≤ (0.25457 / 4) * 0.64641)
  exact product.trans (by norm_num)

theorem commonFrequency_high_mellinFactor_oneHundredFive_le :
    (0.25457 / 4) * sqrt (1.33217 * 0.31234) * (2.154 + 0.34506 * commonFrequencyHighLogMoment 105) ≤
      0.7812245 := by
  have root : sqrt (1.33217 * 0.31234) ≤ (0.64506 : ℝ) := (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have moment : commonFrequencyHighLogMoment 105 ≤ 48.776 := (commonFrequency_high_logMoment_le 105).trans (by norm_num)
  have affine : 2.154 + 0.34506 * commonFrequencyHighLogMoment 105 ≤ (2.154 + 0.34506 * 48.776 : ℝ) := by
    linarith only [moment]
  have product := mul_le_mul (mul_le_mul_of_nonneg_left root (by norm_num : (0 : ℝ) ≤ 0.25457 / 4)) affine
    (show 0 ≤ 2.154 + 0.34506 * commonFrequencyHighLogMoment 105 by
      have positive : 0 ≤ commonFrequencyHighLogMoment 105 := by
        unfold commonFrequencyHighLogMoment upperSwitchSelbergLevel
        rw [log_mul (by norm_num) (pow_ne_zero 2 (exp_pos _).ne'), log_pow, log_exp]
        positivity
      positivity)
    (by norm_num : (0 : ℝ) ≤ (0.25457 / 4) * 0.64506)
  exact product.trans (by norm_num)

#print axioms commonFrequency_high_mellinFactor_ninety_le
#print axioms commonFrequency_high_mellinFactor_oneHundredFive_le

end

end ChenSections.MiddleRevised
