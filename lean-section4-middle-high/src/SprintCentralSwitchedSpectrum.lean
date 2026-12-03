import SprintCentralSwitchedLowEnvelope
import SprintCentralSwitchedNormalizer
import SprintTailSwitchedLegacyHighEnvelope

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised

noncomputable section

def centralSwitchedNominalSpectrumNormalizer (N : ℕ) : ℝ :=
  let length := log (N : ℝ)
  362 * (3 / 32) * length ^ 2 * exp (-length / 2) *
    upperSwitchSelbergLargeCorrection N 7 * upperSwitchEulerCorrection 90 /
      ((1 - upperSwitchEulerError 90) * (log (upperSwitchSelbergLevel length) + 2.535) ^ 2)

/-- The actual low-conductor bound and any checked high-conductor allowance
transport to the physical nonprincipal part with the same two radius factors. -/
theorem centralSwitched_spectral_le_of_high [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N)
    {highRaw highPrice : ℝ} (highNonnegative : 0 ≤ highRaw)
    (highEnvelope : upperSwitchSelbergLargeCorrection N 7 * sprintTailSwitchedLegacyHighEnvelope lower ≤
      (8 * upperSwitchSelbergHeadDensity N) * sqrt (N : ℝ) * highRaw)
    (highNormalized : centralSwitchedNominalSpectrumNormalizer N *
      (highRaw / upperSwitchSelbergLargeCorrection N 7) ≤ highPrice) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    upperSwitchSelbergCompensation length * ‖sprintTailSwitchedLegacySpectralPart lower radius‖ ≤
      (sprintSwitchedRadiusFactor ^ 2 * (0.002331662 * exp (-0.105 * (length - 90)) + highPrice)) *
        (ordinaryHeadVolume N * switchedPilotTailScale N) := by
  intro length radius
  let level := upperSwitchSelbergLevel length
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let missing := (switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList)⁻¹
  let correction := upperSwitchSelbergLargeCorrection N 7
  let compensation := upperSwitchSelbergCompensation length
  let density := 8 * upperSwitchSelbergHeadDensity N
  let unit := ordinaryHeadVolume N * switchedPilotTailScale N
  let normalizer := centralSwitchedNominalSpectrumNormalizer N
  let window := commonFrequencyLowWindowPrice 90 1.84523 0.209 0.61304 4.212 length
  let count := 0.229 * (0.138 * commonFrequencyHarmonicUpper level * commonFrequencyCut length * sqrt level)
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have radiusBound : (radius : ℝ) ≤ level := by
    refine (Nat.floor_le (switchedRadius_pos _).le).trans ?_
    convert sprintSwitched_actualRadius_le_old length using 1 <;> unfold level upperSwitchSelbergLevel <;> ring_nf
  have volumePositive : 0 < switchedAllActiveTailVolume N := by
    have errorPositive : 0 < 1 - upperSwitchEulerError length := by
      linarith only [upperSwitchEulerError_le lower]
    have positive : 0 < 2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) :=
      div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) Manuscript.oddPrime_product_pos)
        errorPositive) (mul_pos (by norm_num) lengthPositive)
    exact pos_of_mul_pos_right (positive.trans_le volumeLower) (by norm_num)
  have unitPositive : 0 < unit := by
    unfold unit switchedPilotTailScale
    positivity [switchedPilotHeadVolume_pos N]
  have correctionPositive : 0 < correction := upperSwitchSelbergLargeCorrection_pos N 7
  have compensationNonnegative : 0 ≤ compensation := upperSwitchSelbergCompensation_nonneg _
  have missingNonnegative : 0 ≤ missing := by
    apply inv_nonneg.mpr (switchedVirtualSurvivalProduct_pos _ ?_).le
    intro prime member
    exact (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (mem_filter.mp (mem_toList.mp member)).1).1
  have windowNonnegative : 0 ≤ window :=
    commonFrequency_lowWindowPrice_nonneg le_rfl lower (by norm_num) (by norm_num)
  have levelLower : 1 ≤ level := (by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lower)
  have countNonnegative : 0 ≤ count := by
    have harmonic := commonFrequency_harmonicUpper_ge_one levelLower
    unfold count commonFrequencyCut
    positivity
  have lowEnvelope := centralSwitched_legacyLowEnvelope_le number lower
  have highEnvelopeDivided :
      sprintTailSwitchedLegacyHighEnvelope lower ≤ density * sqrt (N : ℝ) * highRaw / correction := by
    apply (le_div_iff₀ correctionPositive).mpr
    rw [mul_comm (sprintTailSwitchedLegacyHighEnvelope lower) correction]
    exact highEnvelope
  have raw := (sprintTailSwitched_legacySpectralPart_le lower radiusBound).trans
    (mul_le_mul_of_nonneg_left (add_le_add lowEnvelope highEnvelopeDivided)
      (mul_nonneg (div_nonneg lengthPositive.le (sq_nonneg _)) missingNonnegative))
  have normalized := centralSwitched_normalizer_le (anchor := 90) le_rfl lower volumeLower
    (centralSwitched_actualGSeven_lower lower)
  have lowBound : normalizer * (window * count) ≤ 0.002331662 * exp (-0.105 * (length - 90)) :=
    (commonFrequency_lowPrice_from_normalizer number le_rfl lower windowNonnegative).trans
      (commonFrequency_lowPrice_ninety_le lower)
  have pricesNonnegative : 0 ≤ window * count + highRaw / correction :=
    add_nonneg (mul_nonneg windowNonnegative countNonnegative) (div_nonneg highNonnegative correctionPositive.le)
  apply (div_le_iff₀ unitPositive).mp
  calc
    _ ≤ (compensation * ((length / mass ^ 2) * missing *
        (density * ((sqrt (N : ℝ) * window) * count) + density * sqrt (N : ℝ) * highRaw / correction))) / unit :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left raw compensationNonnegative) unitPositive.le
    _ = (density * length * sqrt (N : ℝ) * missing * compensation / (mass ^ 2 * unit)) *
        (window * count + highRaw / correction) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (sprintSwitchedRadiusFactor ^ 2 * normalizer) * (window * count + highRaw / correction) :=
      mul_le_mul_of_nonneg_right normalized pricesNonnegative
    _ = sprintSwitchedRadiusFactor ^ 2 * (normalizer * (window * count) + normalizer * (highRaw / correction)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add lowBound highNormalized) (sq_nonneg _)

#print axioms centralSwitched_spectral_le_of_high

end

end UnifiedSievePilot
