import SprintCentralSwitchedShortPrefix
import SprintCentralOrdinaryLabelVolume
import SprintCentralOrdinaryLateEnvelopeArithmetic

namespace UnifiedSievePilot

open Real ChenSections.SectionFour ChenSections.LowerRowProof

noncomputable section

/-- Affine upper bound for the actual initial-cutoff prime harmonic mass. -/
def centralEarlyHarmonicEnvelope (length : ℝ) : ℝ :=
  log ((3 / 32 : ℝ) * 94) + (length - 94) / 94 + 0.261512 + 0.003489

private def centralEarlyHarmonicExpBound : Bound (exp (135 / 32 : ℝ)) :=
  centralLateAPExp ((Bound.exact (135 / 32)).transport (by norm_num))

private theorem centralEarlyHarmonicExp_bound :
    2 / ((135 / 16 : ℝ) * 0.003489) ≤ exp (135 / 32 : ℝ) := by
  have sound := (centralEarlyHarmonicExpBound.sound (by decide +kernel)).1
  have rational :
      (2 / ((135 / 16 : ℚ) * 0.003489) : ℚ) ≤ centralEarlyHarmonicExpBound.lo := by
    decide +kernel
  have cast := (Rat.cast_le (K := ℝ)).mpr rational
  push_cast at cast
  exact cast.trans sound

theorem centralEarlyHarmonic_expFee_le {coordinate : ℝ} (lower : (135 / 16 : ℝ) ≤ coordinate) :
    2 * exp (-coordinate / 2) / coordinate ≤ 0.003489 := by
  have coordinatePositive : 0 < coordinate := (by norm_num : (0 : ℝ) < 135 / 16).trans_le lower
  have expCompare : exp (135 / 32 : ℝ) ≤ exp (coordinate / 2) :=
    exp_le_exp.mpr (by linarith only [lower])
  have denominator := mul_le_mul expCompare lower (by norm_num : (0 : ℝ) ≤ 135 / 16) (exp_pos _).le
  have anchor : 2 ≤ (0.003489 : ℝ) * (exp (135 / 32 : ℝ) * (135 / 16)) := by
    have crossed := (div_le_iff₀ (by norm_num : 0 < (135 / 16 : ℝ) * 0.003489)).mp centralEarlyHarmonicExp_bound
    nlinarith only [crossed]
  rw [show -coordinate / 2 = -(coordinate / 2) by ring, exp_neg, ← div_eq_mul_inv, div_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact anchor.trans (mul_le_mul_of_nonneg_left denominator (by norm_num))

theorem centralEarlyHarmonic_le {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    shortReciprocalPrefix (exp ((3 / 32) * length)) ≤ centralEarlyHarmonicEnvelope length := by
  obtain ⟨lowerCutoff, upperCutoff⟩ := centralOrdinaryLabel_cutoff_bounds lower upper
  have signed := centralSwitched_shortDefect_early
    ((by norm_num : (4500 : ℝ) ≤ 4607).trans lowerCutoff)
    (upperCutoff.le.trans (by norm_num))
  have fee := centralEarlyHarmonic_expFee_le
    (show (135 / 16 : ℝ) ≤ (3 / 32) * length from by linarith only [lower])
  have positive : (0 : ℝ) < (3 / 32) * length := by linarith only [lower]
  have tangent := Real.log_le_sub_one_of_pos
    (div_pos positive (by norm_num : (0 : ℝ) < (3 / 32) * 94))
  rw [log_div positive.ne' (by norm_num)] at tangent
  have ratio : (3 / 32 : ℝ) * length / ((3 / 32) * 94) - 1 = (length - 94) / 94 := by ring
  rw [ratio] at tangent
  unfold upperShortLogDefect at signed
  unfold centralEarlyHarmonicEnvelope
  linarith only [signed, fee, tangent]

#print axioms centralEarlyHarmonic_le

end
end UnifiedSievePilot
