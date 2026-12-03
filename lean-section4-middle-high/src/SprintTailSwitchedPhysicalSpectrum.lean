import SprintTailSwitchedLegacyTransport
import SprintTailSwitchedLegacyLowEnvelope
import SprintTailSwitchedLegacyHighEnvelope
import SprintTailSwitchedLegacyDiagonal
import SprintTailSwitchedLegacyNormalize
import SprintTailPreviousHighBand
import ChenSections.MiddleRevisedCentralFrequencyHighAnchorNumbers
import ChenSections.MiddleRevisedCentralFrequencyHighDecay

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised

noncomputable section

/-- Normalize and charge the actual switched nonprincipal contribution,
using the two verified historical positive envelopes at the new radius. -/
theorem sprintTailSwitched_spectralPart_le_of_normalizers [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N)
    (denominatorLower : let length := log (N : ℝ)
      let radius := ⌊switchedRadius length⌋₊
      (5 / (32 * UpperProduct.infiniteTwinProduct)) * (log (switchedRadius length) + 2.535) ≤
        switchedDivisorMass (switchedEligiblePrimes radius) radius) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
    ‖sprintTailSwitchedLegacySpectralPart lower radius‖ ≤
      (sprintSwitchedRadiusFactor ^ 2 * sprintTailPreviousSpectrum length) *
        (ordinaryHeadVolume N * switchedPilotTailScale N) := by
  intro length radius lower
  let level := upperSwitchSelbergLevel length
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let missing := (switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList)⁻¹
  let correction := upperSwitchSelbergLargeCorrection N 7
  let density := 8 * upperSwitchSelbergHeadDensity N
  let unit := ordinaryHeadVolume N * switchedPilotTailScale N
  let normalizer := 362 * (3 / 32) * length ^ 2 * exp (-length / 2) * correction * upperSwitchEulerCorrection 105 /
    ((1 - upperSwitchEulerError 105) * (log level + 2.535) ^ 2)
  let window := commonFrequencyLowWindowPrice 105 1.83139 0.20756 0.53530 3.592 length
  let count := 0.229 * (0.138 * commonFrequencyHarmonicUpper level * commonFrequencyCut length * sqrt level)
  let factor := commonFrequencyHighConductorFactor length 105 1.33217
  let mellin := commonFrequencyHighMellinPrice 1.33217 0.31234 2.154 0.34506 length
  let low := 0.000332889 * exp (-0.105 * (length - 105))
  let high := 0.003930863 * exp (-0.0114 * (length - 105))
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have anchor : 105 ≤ length := by dsimp [length]; linarith only [tail]
  have anchorLower : (90 : ℝ) ≤ 105 := by norm_num
  have lengthPos : 0 < length := by linarith only [anchor]
  have radiusBound : (radius : ℝ) ≤ level := by
    refine (Nat.floor_le (switchedRadius_pos _).le).trans ?_
    convert sprintSwitched_actualRadius_le_old length using 1 <;> unfold level upperSwitchSelbergLevel <;> ring_nf
  have volumePos : 0 < switchedAllActiveTailVolume N := by
    have errorPos : 0 < 1 - upperSwitchEulerError length := by linarith only [upperSwitchEulerError_le lower]
    have positive : 0 < 2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) :=
      div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) Manuscript.oddPrime_product_pos)
        errorPos) (mul_pos (by norm_num) lengthPos)
    have bound : 0 < (5 / 16 : ℝ) * switchedAllActiveTailVolume N := positive.trans_le volumeLower
    exact pos_of_mul_pos_right bound (by norm_num)
  have unitPos : 0 < unit := by unfold unit switchedPilotTailScale; positivity [switchedPilotHeadVolume_pos N]
  have correctionPos : 0 < correction := upperSwitchSelbergLargeCorrection_pos N 7
  have densityNN : 0 ≤ density := by unfold density; positivity [upperSwitchSelbergHeadDensity_pos N]
  have missingNN : 0 ≤ missing := by
    apply inv_nonneg.mpr (switchedVirtualSurvivalProduct_pos _ ?_).le
    intro p member
    exact (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (mem_filter.mp (mem_toList.mp member)).1).1
  have windowNN : 0 ≤ window := commonFrequency_lowWindowPrice_nonneg anchorLower lower (by norm_num) (by norm_num)
  have levelLower : 1 ≤ level := (by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lower)
  have countNN : 0 ≤ count := by
    have harmonic := commonFrequency_harmonicUpper_ge_one levelLower
    unfold count commonFrequencyCut
    positivity
  have factorNN : 0 ≤ factor := by unfold factor commonFrequencyHighConductorFactor; positivity
  have mellinNN : 0 ≤ mellin := commonFrequency_highMellinPrice_nonneg lower (by norm_num) (by norm_num)
  have lowEnvelope := sprintTailSwitched_legacyLowPrimeEnvelope_le number anchor
  have highEnvelope : sprintTailSwitchedLegacyHighEnvelope lower ≤
      density * sqrt (N : ℝ) * (factor * mellin) / correction := by
    apply (le_div_iff₀ correctionPos).mpr
    rw [mul_comm (sprintTailSwitchedLegacyHighEnvelope lower) correction]
    exact sprintTailSwitched_legacyHighEnvelope_at105 number tail
      (sprintTailSwitched_shortDiagonal_tail tail) (sprintTailSwitched_longDiagonal_tail tail)
  have raw := (sprintTailSwitched_legacySpectralPart_le lower radiusBound).trans
    (mul_le_mul_of_nonneg_left (add_le_add lowEnvelope highEnvelope)
      (mul_nonneg (div_nonneg lengthPos.le (sq_nonneg _)) missingNN))
  have normBound := sprintTailSwitched_legacyNormalizer_le tail anchorLower anchor volumeLower denominatorLower
  have lowBound : normalizer * (window * count) ≤ low := by
    exact (commonFrequency_lowPrice_from_normalizer number anchorLower anchor windowNN).trans
      (commonFrequency_lowPrice_oneHundredFive_le anchor)
  have highBound : normalizer * (factor * mellin / correction) ≤ high := by
    have price : normalizer * (factor * mellin / correction) ≤
        commonFrequencyHighNormalizedPrice 105 1.33217 0.31234 2.154 0.34506 length := by
      refine le_trans ?_ (commonFrequency_highPrice_from_normalizer anchorLower lower
        (by norm_num : (0 : ℝ) ≤ 2.154) (by norm_num : (0 : ℝ) ≤ 0.34506))
      apply le_of_eq
      unfold normalizer factor mellin level
      simp only [div_eq_mul_inv, mul_inv_rev]
      field_simp [correctionPos.ne']
    have shortCount := commonFrequency_high_shortCountSqrt_le (shortCap := 0.05830) (lengthCap := 0.01883)
      (by norm_num) (sub_nonneg.mpr anchor)
    have decay := commonFrequency_highPrice_decay (growth := 0.01022) (extra := 0) (decay := 0.0114)
      anchorLower anchor (by norm_num : (0 : ℝ) < 1.33217) (by norm_num : (0 : ℝ) ≤ 2.154)
      (by norm_num : (0 : ℝ) ≤ 0.34506) (by norm_num) commonFrequency_high_mellinRate_oneHundredFive
      (show commonFrequencyHighMellinPrice 1.33217 0.31234 2.154 0.34506 105 ≤ 0.779382 from
        commonFrequency_high_mellinAnchor_oneHundredFive_le)
      commonFrequency_highAnchors_oneHundredFive.1 commonFrequency_highAnchors_oneHundredFive.2.1
      commonFrequency_highAnchors_oneHundredFive.2.2
      (by simpa only [neg_zero, zero_mul, exp_zero, mul_one] using shortCount) (by norm_num)
    exact price.trans (decay.trans (mul_le_mul_of_nonneg_right commonFrequency_highFrozenPrice_oneHundredFive_le (exp_pos _).le))
  have chargesNN : 0 ≤ window * count + factor * mellin / correction :=
    add_nonneg (mul_nonneg windowNN countNN) (div_nonneg (mul_nonneg factorNN mellinNN) correctionPos.le)
  apply (div_le_iff₀ unitPos).mp
  calc
    _ ≤ ((length / mass ^ 2) * missing *
        (density * ((sqrt (N : ℝ) * window) * count) + density * sqrt (N : ℝ) * (factor * mellin) / correction)) / unit :=
      div_le_div_of_nonneg_right raw unitPos.le
    _ = (density * length * sqrt (N : ℝ) * missing / (mass ^ 2 * unit)) *
        (window * count + factor * mellin / correction) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (sprintSwitchedRadiusFactor ^ 2 * normalizer) * (window * count + factor * mellin / correction) :=
      mul_le_mul_of_nonneg_right normBound chargesNN
    _ = sprintSwitchedRadiusFactor ^ 2 * (normalizer * (window * count) + normalizer * (factor * mellin / correction)) := by ring
    _ ≤ sprintSwitchedRadiusFactor ^ 2 * (low + high) :=
      mul_le_mul_of_nonneg_left (add_le_add lowBound highBound) (sq_nonneg _)
    _ = _ := by simp only [low, high, sprintTailPreviousSpectrum, neg_mul]

#print axioms sprintTailSwitched_spectralPart_le_of_normalizers

end

end UnifiedSievePilot
