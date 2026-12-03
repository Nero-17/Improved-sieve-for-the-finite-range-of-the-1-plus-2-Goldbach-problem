import SprintCentralSwitchedShortPrefix
import SprintCentralAbelLowActualPrice
import SprintCentralVolumeAnchor

namespace UnifiedSievePilot

open Real Set ChenSections ChenSections.MiddleRevised ChenSections.SectionFour

open private centralHarmonicPrefixBefore_le_prefix from SprintCentralAbelLowActualPrice
open private centralAbel_log592900_lower from SprintCentralAbelFiniteContinuation
open private centralVolume_high_fee from SprintCentralVolumeAnchor

noncomputable section

private theorem centralOrdinary_cutoff_at108_ge : (24587 : ℝ) ≤ exp (81 / 8 : ℝ) := by
  have bound := (ordinaryRationalExp_sound (argument := (81 / 8 : ℚ)) (scale := 11) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound
  linarith only [bound]

private theorem centralOrdinary_cutoff_right_defect [GeneralizedRiemannHypothesis] {u : ℝ}
    (lower : 81 / 8 ≤ u) : upperShortLogDefect 0.26157 u ≤ 0.00125 := by
  rcases le_or_gt (exp u) 2511434 with finite | late
  · have threshold : (4500 : ℝ) ≤ exp u :=
      (by norm_num : (4500 : ℝ) ≤ 24587).trans (centralOrdinary_cutoff_at108_ge.trans (exp_le_exp.mpr lower))
    have signed := centralSwitched_shortDefect_early threshold finite
    have anchor : (157 : ℝ) ≤ exp (81 / 16) := by
      have bound := (ordinaryRationalExp_sound (argument := (81 / 16 : ℚ)) (scale := 6) (terms := 9)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound
      linarith only [bound]
    have exponential : (157 : ℝ) ≤ exp (u / 2) :=
      anchor.trans (exp_le_exp.mpr (by linarith only [lower]))
    have price : 2 * exp (-u / 2) / u ≤ 2 / (157 * (81 / 8 : ℝ)) := by
      rw [show -u / 2 = -(u / 2) by ring, exp_neg, ← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul exponential lower (by norm_num) (exp_pos _).le)
    linarith only [signed, price]
  · exact (centralSwitched_shortDefect_medium late.le).trans (by norm_num)

private theorem centralOrdinary_cutoff_mid_fee {left : ℝ} (lower : 592900 ≤ left) :
    (2.002 : ℝ) / (sqrt left * log left) ≤ 0.0002 := by
  have root : (770 : ℝ) ≤ sqrt left := by
    apply (le_sqrt (by norm_num) (by linarith only [lower])).mpr
    norm_num
    exact lower
  have logLower : (13 : ℝ) ≤ log left :=
    (by linarith only [centralAbel_log592900_lower] : (13 : ℝ) ≤ log 592900).trans
      (log_le_log (by norm_num) lower)
  have denominator := mul_le_mul root logLower (by norm_num : (0 : ℝ) ≤ 13) (sqrt_nonneg _)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) denominator).trans (by norm_num)

private theorem centralOrdinary_cutoff_margin_592900 [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : 592900 ≤ left) (baseUpper : left ≤ 2500000) (ordered : left ≤ right) :
    reciprocalPrimeMass left right ≤ log (log right) - log (log left) + 0.0003 := by
  have leftOne : (1 : ℝ) < left := by linarith only [lower]
  have leftBillion : left ≤ (10 : ℝ)^9 := baseUpper.trans (by norm_num)
  have start := (centralAbel_finite_theta lower leftBillion).1
  have leftBoundary : -reciprocalKernel left * (Chebyshev.theta left - left) ≤ 0.0002 := by
    have positive : 0 < left := by linarith only [lower]
    have logPos := log_pos leftOne
    have factor := mul_le_mul_of_nonneg_left start
      (show 0 ≤ reciprocalKernel left from by unfold reciprocalKernel; positivity)
    calc
      _ ≤ reciprocalKernel left * (2.002 * sqrt left) := by linarith only [factor]
      _ = 2.002 / (sqrt left * log left) := by
        unfold reciprocalKernel
        field_simp [positive.ne', logPos.ne', (sqrt_pos.mpr positive).ne']
        nlinarith only [sq_sqrt positive.le]
      _ ≤ _ := centralOrdinary_cutoff_mid_fee lower
  have finite (x : ℝ) (fromLeft : left ≤ x) (toRight : x ≤ (10 : ℝ)^9) :
      reciprocalPrimeMass left x ≤ log (log x) - log (log left) + 0.0002 :=
    reciprocalPrimeMass_le_of_theta_le_self leftOne fromLeft
      (fun t member => by linarith only [(centralAbel_finite_theta (lower.trans member.1)
        (member.2.trans toRight)).2, sqrt_nonneg t]) leftBoundary
  rcases le_or_gt right ((10 : ℝ)^9) with before | beyond
  · exact (finite right ordered before).trans (by linarith)
  have near := finite (10^9) leftBillion le_rfl
  have far := reciprocalPrimeMass_le_of_schoenfeld
    (show (1 : ℝ) < (10 : ℝ)^9 by norm_num) beyond.le
    (fun x member => centralAbel_theta_schoenfeld member.1)
  have farBound : reciprocalPrimeMass ((10 : ℝ)^9) right ≤
      log (log right) - log (log ((10 : ℝ)^9)) + 0.000092 := by
    refine far.trans ?_
    gcongr
    exact centralVolume_high_fee
  have total := centralHarmonicPrefix_add_mass ordered
  have leftExact := centralHarmonicPrefix_add_mass leftBillion
  have rightExact := centralHarmonicPrefix_add_mass beyond.le
  have same := total.symm.trans rightExact
  rw [leftExact, add_assoc] at same
  have split := add_left_cancel same
  rw [split]
  calc
    _ ≤ _ := add_le_add near farBound
    _ = log (log right) - log (log left) + 0.000292 := by ring
    _ ≤ _ := add_le_add le_rfl (by norm_num)

/-- Uniform actual harmonic discrepancy at the central ordinary cutoff.
Multiplication by the Selberg ramp reduces this fee further. -/
theorem centralOrdinary_cutoffHarmonic_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : exp (81 / 8 : ℝ) ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass left right ≤ log (log right) - log (log left) + 0.0015 := by
  have leftLarge := centralOrdinary_cutoff_at108_ge.trans lower
  rcases le_or_gt left 592900 with small | large
  · have leftPositive : 0 < left := (by norm_num : (0 : ℝ) < 24587).trans_le leftLarge
    have rightPositive := leftPositive.trans_le ordered
    have rightLog : (81 / 8 : ℝ) ≤ log right := (le_log_iff_exp_le rightPositive).mpr (lower.trans ordered)
    have rightSigned := centralOrdinary_cutoff_right_defect rightLog
    unfold upperShortLogDefect at rightSigned
    rw [exp_log rightPositive] at rightSigned
    change centralHarmonicPrefix right - log (log right) - 0.26157 ≤ 0.00125 at rightSigned
    have leftSigned := UpperShortMiddleCertificate.middleShortPrefixBefore_defect_ge leftLarge small
    have jump := centralHarmonicPrefixBefore_le_prefix leftPositive.le
    have prefixSplit := centralHarmonicPrefix_add_mass ordered
    linarith only [leftSigned, jump, rightSigned, prefixSplit]
  · rcases le_or_gt left 2500000 with finite | asymptotic
    · exact (centralOrdinary_cutoff_margin_592900 large.le finite ordered).trans (by linarith)
    · exact (centralAbel_harmonic_wide_le asymptotic.le ordered).trans (by linarith)

#print axioms centralOrdinary_cutoffHarmonic_le

end
end UnifiedSievePilot
