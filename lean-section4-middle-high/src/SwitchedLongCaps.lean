import OrdinaryDirectedLog
import SwitchedRadialKernel
import SwitchedSpectralConstants
import SwitchedLongCollision

namespace UnifiedSievePilot

open Real

set_option maxRecDepth 15000
set_option maxHeartbeats 0

private theorem pilotLong_rationalLog_between {n d : ℕ} {lower upper : ℚ}
    (positive : 0 < d) (ordered : d ≤ n)
    (lowerCheck : lower ≤ (ordinaryRationalLogStep n d 14).1)
    (upperCheck : (ordinaryRationalLogStep n d 14).2 ≤ upper) :
    (lower : ℝ) ≤ log ((n : ℝ) / d) ∧ log ((n : ℝ) / d) ≤ (upper : ℝ) := by
  obtain ⟨lowerLog, upperLog⟩ := ordinaryRationalLogStep_sound positive ordered 14
  exact ⟨(Rat.cast_le.mpr lowerCheck).trans lowerLog, upperLog.trans (Rat.cast_le.mpr upperCheck)⟩

theorem switchedPilot_longCompanionLog :
    log (((1 - 31 / 96) * (46.67 : ℝ) - (3 / 32) * 46.43) / ((31 / 96) * 46.67)) ≤ 0.5922 := by
  have bounds := pilotLong_rationalLog_between (n := 261568) (d := 144677)
    (lower := 0) (upper := 0.5922)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  convert bounds.2 using 1 <;> norm_num

theorem switchedPilot_longShortMassLog :
    log (((1 - 2 * (31 / 96)) * (46.67 : ℝ)) / ((3 / 32) * 46.43)) ≤ 1.334292 := by
  have bounds := pilotLong_rationalLog_between (n := 158678) (d := 41787)
    (lower := 0) (upper := 1.334292)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  convert bounds.2 using 1 <;> norm_num

private theorem pilotLong_tangentLog :
    log (((1 - 31 / 96) * (46.67 : ℝ) - 9) / ((31 / 96) * 46.67)) ≤ 0.405187 := by
  have bounds := pilotLong_rationalLog_between (n := 216955) (d := 144677)
    (lower := 0) (upper := 0.405187)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  convert bounds.2 using 1 <;> norm_num

theorem switchedPilot_longAtomContinuousCap :
    (1 / 4 : ℝ) * switchedLongGateDensity
      (1 - ((3 / 32) * 46.43) / 46.67) (31 / 96) (31 / 96) ≤ 0.326553 := by
  unfold switchedLongGateDensity
  rw [ite_eq_left (by norm_num)]
  have bound : log (261568 / (144677 : ℝ)) ≤ 0.592191 := by
    have bounds := pilotLong_rationalLog_between (n := 261568) (d := 144677)
      (lower := 0) (upper := 0.592191)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    convert bounds.2 using 1 <;> norm_num
  rw [show ((1 - (3 / 32 * (46.43 : ℝ)) / 46.67 - 31 / 96) *
      (1 - (3 / 32 * (46.43 : ℝ)) / 46.67 - 31 / 96) / ((31 / 96) * (31 / 96))) =
    (261568 / 144677) * (261568 / 144677) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  have payment := mul_le_mul_of_nonneg_left (add_le_add bound bound)
    (show (0 : ℝ) ≤ (1 / 4) / (1 - ((3 / 32) * 46.43) / 46.67) by norm_num)
  calc
    _ = (1 / 4) / (1 - ((3 / 32) * 46.43) / 46.67) *
        (log (261568 / (144677 : ℝ)) + log (261568 / (144677 : ℝ))) := by ring
    _ ≤ _ := payment.trans (by norm_num)

theorem switchedPilot_longCompanionTangentCap :
    log (((1 - 2 * (31 / 96)) * (46.67 : ℝ)) / ((3 / 32) * 46.43)) *
      log (((1 - 31 / 96) * (46.67 : ℝ) - 9) / ((31 / 96) * 46.67)) +
      (9 * log (((1 - 2 * (31 / 96)) * (46.67 : ℝ)) / ((3 / 32) * 46.43)) -
        ((1 - 2 * (31 / 96)) * 46.67 - (3 / 32) * 46.43)) /
        ((1 - 31 / 96) * 46.67 - 9) +
      0.010681 * log (((1 - 31 / 96) * (46.67 : ℝ) - (3 / 32) * 46.43) / ((31 / 96) * 46.67)) ≤
      0.53956 := by
  have product := mul_le_mul switchedPilot_longShortMassLog pilotLong_tangentLog
    (Real.log_nonneg (by norm_num)) (by norm_num)
  have fraction := div_le_div_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_left switchedPilot_longShortMassLog
      (show (0 : ℝ) ≤ 9 by norm_num)) ((1 - 2 * (31 / 96)) * 46.67 - (3 / 32) * 46.43))
    (show 0 ≤ (1 - 31 / 96) * (46.67 : ℝ) - 9 by norm_num)
  have prefixBound := mul_le_mul_of_nonneg_left switchedPilot_longCompanionLog
    (show (0 : ℝ) ≤ 0.010681 by norm_num)
  exact (add_le_add (add_le_add product fraction) prefixBound).trans (by norm_num)

theorem switchedPilot_longNormalizerCap :
    (1 : ℝ) / ((2.14905 : ℝ) * (switchedSpectralEuler79 : ℝ)) ≤ 0.883 := by
  norm_num [switchedSpectralEuler79]

theorem switchedPilot_longFeeArithmetic :
    (0.883 : ℝ) * 10.372 * (2 * 0.0000863 * 0.53956 + 0.0000863 ^ 2 * 1.345) ≤ 0.000871 := by
  norm_num

theorem switchedPilot_longCollisionArithmetic :
    (0.883 : ℝ) * (0.326553 + 10.372 * (2 * 0.0000863 * 0.5922 + 0.0000863 ^ 2)) *
      0.002066885 ≤ 0.000599 := by
  norm_num

#print axioms switchedPilot_longAtomContinuousCap
#print axioms switchedPilot_longCompanionTangentCap
#print axioms switchedPilot_longNormalizerCap
#print axioms switchedPilot_longFeeArithmetic
#print axioms switchedPilot_longCollisionArithmetic

end UnifiedSievePilot
