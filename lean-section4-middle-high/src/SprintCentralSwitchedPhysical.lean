import SprintCentralSwitchedCollision
import SprintCentralSwitchedSpectrum
import SprintCentralSwitchedPrincipal
import SprintCentralSwitchedHighEnvelope
import SprintCentralSwitchedDiagonals
import SprintCentralSwitchedHighDecay
import SprintCentralSwitchedHighCompression
import SprintCentralSwitchedLongPrice
import SprintTailSwitchedCompression
import SprintTailSwitched
import SprintTailSwitchedLegacyDecompose
import SprintCentralSieveExponential
import SprintCentralAbelLowActualPrice

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.MiddleRevised
  ChenSections.LowerRowProof

noncomputable section

private def centralSwitchedHighPrice (length : ℝ) : ℝ :=
  0.004441 / exp (0.0141 * (length - 90)) + 0.002683 / exp (0.0831 * (length - 90))

private theorem centralSwitched_spectrum_le_of_prefix [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N)
    (prefixLower : ∀ x : ℝ, 4559 ≤ x →
      -(0.000222 : ℝ) ≤ centralHarmonicPrefix x - log (log x) - meisselMertensConstant) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    upperSwitchSelbergCompensation length * ‖sprintTailSwitchedLegacySpectralPart lower radius‖ ≤
      (sprintSwitchedRadiusFactor ^ 2 *
        (0.002331662 * exp (-0.105 * (length - 90)) + centralSwitchedHighPrice length)) *
        (ordinaryHeadVolume N * switchedPilotTailScale N) := by
  let length := log (N : ℝ)
  let factor := commonFrequencyHighConductorFactor length 90 1.33471
  let mellin := commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 length
  let correction := upperSwitchSelbergLargeCorrection N 7
  have correctionPositive : 0 < correction := upperSwitchSelbergLargeCorrection_pos N 7
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have factorNonnegative : 0 ≤ factor := by unfold factor commonFrequencyHighConductorFactor; positivity
  have mellinNonnegative : 0 ≤ mellin := commonFrequency_highMellinPrice_nonneg lower (by norm_num) (by norm_num)
  have envelope := centralSwitched_legacyHighEnvelope_le number lower
    (centralSwitched_shortDiagonal_le lower prefixLower) (centralSwitched_longDiagonal_le lower)
  refine centralSwitched_spectral_le_of_high lower volumeLower
    (mul_nonneg factorNonnegative mellinNonnegative) envelope ?_
  have normalized :
      centralSwitchedNominalSpectrumNormalizer N * ((factor * mellin) / correction) ≤
        commonFrequencyHighNormalizedPrice 90 1.33471 0.31306 2.173 0.3502 length := by
    refine le_trans ?_ (commonFrequency_highPrice_from_normalizer le_rfl lower
      (by norm_num : (0 : ℝ) ≤ 2.173) (by norm_num : (0 : ℝ) ≤ 0.3502))
    apply le_of_eq
    unfold centralSwitchedNominalSpectrumNormalizer factor mellin
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [correctionPositive.ne']
    simp only [length, correction, div_eq_mul_inv, mul_inv_rev]
    ring
  exact normalized.trans ((centralSwitched_high_rawPrice_le lower).trans
    (centralSwitched_high_twoBands_le (sub_nonneg.mpr lower)))

private theorem centralSwitched_two_band_bundle {length : ℝ} (lower : 90 ≤ length) :
    0.00005011 * exp (-0.139 * (length - 90)) +
      (0.002331662 * exp (-0.105 * (length - 90)) + centralSwitchedHighPrice length) ≤
      0.004671 / exp (0.0141 * (length - 90)) + 0.005212 / exp (0.105 * (length - 90)) := by
  let offset := length - 90
  have nonnegative : 0 ≤ offset := sub_nonneg.mpr lower
  have fast := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -0.139 * offset ≤ -(0.105 * offset) by linarith only [nonnegative]))
    (by norm_num : (0 : ℝ) ≤ 0.00005011)
  have fastBound : 0.00005011 * exp (-0.139 * offset) + 0.002331662 * exp (-0.105 * offset) ≤
      0.002383 * exp (-(0.105 * offset)) := by
    rw [show -0.105 * offset = -(0.105 * offset) by ring]
    linarith only [fast, exp_pos (-(0.105 * offset))]
  unfold centralSwitchedHighPrice
  have combined := sprintSwitchedCompression offset
  simp only [exp_neg, div_eq_mul_inv] at combined ⊢
  change 0.00005011 * exp (-0.139 * offset) +
    (0.002331662 * exp (-0.105 * offset) +
      (0.004441 * (exp (0.0141 * offset))⁻¹ + 0.002683 * (exp (0.0831 * offset))⁻¹)) ≤ _
  rw [show -0.105 * offset = -(0.105 * offset) by ring]
  rw [show -0.105 * offset = -(0.105 * offset) by ring, exp_neg] at fastBound
  simp only [exp_neg]
  linarith only [fastBound, combined]

private theorem centralSwitched_price_from_components {length : ℝ} (lower : 90 ≤ length) :
    sprintSwitchedRadiusFactor * (upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) +
        0.00005011 * exp (-0.139 * (length - 90))) +
      sprintSwitchedRadiusFactor ^ 2 *
        (0.002331662 * exp (-0.105 * (length - 90)) + centralSwitchedHighPrice length) ≤
      centralSwitchedPrice length := by
  let principal := upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length)
  let spectrum := 0.004671 / exp (0.0141 * (length - 90)) + 0.005212 / exp (0.105 * (length - 90))
  let fee := 0.00005011 * exp (-0.139 * (length - 90))
  let rawSpectrum := 0.002331662 * exp (-0.105 * (length - 90)) + centralSwitchedHighPrice length
  let radiusFactor := sprintSwitchedRadiusFactor
  have radiusGeOne : 1 ≤ radiusFactor := by norm_num [radiusFactor, sprintSwitchedRadiusFactor]
  have radiusNonnegative : 0 ≤ radiusFactor := zero_le_one.trans radiusGeOne
  have lengthPositive : 0 < length := by linarith only [lower]
  have nonnegative (rate : ℝ) (rateNonnegative : 0 ≤ rate) :
      1 ≤ exp (rate * (length - 90)) :=
    one_le_exp_iff.mpr (mul_nonneg rateNonnegative (sub_nonneg.mpr lower))
  have priceBound (amount rate : ℝ) (amountNonnegative : 0 ≤ amount) (rateNonnegative : 0 ≤ rate) :
      amount / exp (rate * (length - 90)) ≤ amount := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    have increased := mul_le_mul_of_nonneg_left (nonnegative rate rateNonnegative) amountNonnegative
    simpa only [mul_one] using increased
  have spectrumUpper : spectrum ≤ 0.009883 := by
    have first := priceBound 0.004671 0.0141 (by norm_num) (by norm_num)
    have second := priceBound 0.005212 0.105 (by norm_num) (by norm_num)
    unfold spectrum
    linarith only [first, second]
  have oldPrincipal : principal ≤ sprintSwitchedOldRadialPrice length := by
    rw [sprintSwitchedOldRadialPrice_eq lengthPositive]
    unfold principal upperSwitchPrincipalNormalizer upperSwitchEulerCorrection upperSwitchEulerError
      sprintSwitchedEulerCorrection
    exact le_add_of_nonneg_right (by positivity)
  have principalUpper := oldPrincipal.trans (sprintSwitchedOldRadialPrice_le lower)
  have principalAtFreeze : principal ≤ 0.198498 := by
    have radial := sprintTailRadial_antitone le_rfl lower
    have correction := priceBound 0.000546 (3 / 32) (by norm_num) (by norm_num)
    have mertens : (0.000647 * 90) / (length * exp ((3 / 64) * (length - 90))) ≤ 0.000647 := by
      apply (div_le_iff₀ (mul_pos lengthPositive (exp_pos _))).mpr
      nlinarith only [lower, mul_le_mul_of_nonneg_left (nonnegative (3 / 64) (by norm_num)) lengthPositive.le]
    have reserve : (1 : ℝ) / (10 : ℝ) ^ 58 ≤ 0.000000000001 := by norm_num
    have radialSharp : sprintTailRadial 90 ≤ 0.1973048 := by norm_num [sprintTailRadial]
    linarith only [principalUpper, radial, radialSharp, correction, mertens, reserve]
  have totalAtFreeze : principal + spectrum ≤ 0.208381 := by
    linarith only [principalAtFreeze, spectrumUpper]
  have radiusPaid : radiusFactor * principal + radiusFactor ^ 2 * spectrum ≤ principal + spectrum + 0.000046381 := by
    have p := mul_le_mul_of_nonneg_left totalAtFreeze (show 0 ≤ radiusFactor - 1 by linarith only [radiusGeOne])
    have q := mul_le_mul_of_nonneg_left spectrumUpper
      (show 0 ≤ radiusFactor ^ 2 - radiusFactor by norm_num [radiusFactor, sprintSwitchedRadiusFactor])
    have budget : (radiusFactor - 1) * 0.208381 + (radiusFactor ^ 2 - radiusFactor) * 0.009883 ≤ 0.000046381 := by
      norm_num [radiusFactor, sprintSwitchedRadiusFactor]
    nlinarith only [(add_le_add p q).trans budget]
  have feePaid : radiusFactor * fee ≤ radiusFactor ^ 2 * fee := by
    apply mul_le_mul_of_nonneg_right _ (by unfold fee; positivity)
    nlinarith only [mul_nonneg radiusNonnegative (sub_nonneg.mpr radiusGeOne)]
  have spectrumPaid : radiusFactor ^ 2 * (fee + rawSpectrum) ≤ radiusFactor ^ 2 * spectrum :=
    mul_le_mul_of_nonneg_left (centralSwitched_two_band_bundle lower) (sq_nonneg _)
  have radialBound := sprintSwitchedRadialCompression lower
  have finalPrice : principal + spectrum + 0.000046381 ≤ sprintTailSwitchedExponential length := by
    unfold spectrum sprintTailSwitchedExponential
    have reserve : (1 : ℝ) / (10 : ℝ) ^ 58 + 0.000046381 ≤ 0.000046382 := by norm_num
    linarith only [principalUpper, radialBound, reserve]
  apply le_trans _ ((finalPrice.trans (central_switched_exponential_le_cubic lower)))
  change radiusFactor * (principal + fee) + radiusFactor ^ 2 * rawSpectrum ≤ principal + spectrum + 0.000046381
  rw [mul_add]
  rw [mul_add] at spectrumPaid
  linarith only [feePaid, spectrumPaid, radiusPaid]

/-- The actual middle switched square fits the manuscript's cubic price
after supplying the physical volume, signed short prefix, and radial comparison. -/
theorem centralSwitched_core_le_price_of_analytic_inputs [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N)
    (prefixLower : ∀ x : ℝ, 4559 ≤ x →
      -(0.000222 : ℝ) ≤ centralHarmonicPrefix x - log (log x) - meisselMertensConstant)
    (radial : let length := log (N : ℝ)
      sprintTailSwitchedRawWide length ≤ (0.27629 - 1.345 / length) + centralSwitchedLongRawFee length) :
    let length := log (N : ℝ)
    switchedCoreScore N ⌊switchedRadius length⌋₊ ≤ centralSwitchedPrice length *
      (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N) := by
  intro length
  let radius := ⌊switchedRadius length⌋₊
  let unit := ordinaryHeadVolume N * switchedPilotTailScale N
  let compensation := upperSwitchSelbergCompensation length
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  obtain ⟨cutoff, radiusAbove⟩ := sprintSwitched_geometry ((by norm_num : (42 : ℝ) ≤ 90).trans lower)
  have radiusLower : 7 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos _).le).mpr
    (by exact_mod_cast cutoff.le.trans radiusAbove)
  have radiusBelow : (radius : ℝ) < exp ((31 / 96) * length) := by
    refine (Nat.floor_le (switchedRadius_pos _).le).trans_lt ?_
    convert switchedRadius_lt_longGate lengthPositive using 1 <;> ring_nf
  have compensationNN := upperSwitchSelbergCompensation_nonneg length
  have volumeNN : 0 ≤ switchedAllActiveTailVolume N := by
    unfold switchedAllActiveTailVolume
    apply Finset.prod_nonneg
    intro p member
    have large : (2 : ℝ) < p := by
      have := (Finset.mem_filter.mp member).2.1
      exact_mod_cast (show 2 < p by omega)
    unfold switchedVirtualSurvival
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
  have unitNN : 0 ≤ unit := by unfold unit switchedPilotTailScale; positivity [switchedPilotHeadVolume_pos N]
  have decomposition := congrArg Complex.re (sprintTailSwitched_smoothCore_eq_legacyParts lower number radiusLower radiusBelow)
  simp only [Complex.ofReal_re, Complex.add_re] at decomposition
  have principal := centralSwitched_principal_le_of_volume lower volumeLower
  have spectral := (mul_le_mul_of_nonneg_left
      (Complex.re_le_norm (sprintTailSwitchedLegacySpectralPart lower radius)) compensationNN).trans
    (centralSwitched_spectrum_le_of_prefix lower volumeLower prefixLower)
  have rawUpper :
      upperSwitchPrincipalNormalizer length * sprintTailSwitchedRawWide length ≤
        upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) +
          0.00005011 * exp (-0.139 * (length - 90)) := by
    have multiplied := mul_le_mul_of_nonneg_left radial (upperSwitchPrincipalNormalizer_bounds lower).1
    rw [mul_add] at multiplied
    exact multiplied.trans (add_le_add le_rfl (centralSwitched_longPrice_le lower))
  have radiusNN : 0 ≤ sprintSwitchedRadiusFactor := by norm_num [sprintSwitchedRadiusFactor]
  have wholePrincipal := principal.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rawUpper radiusNN) unitNN)
  let principalPrice := sprintSwitchedRadiusFactor *
    (upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) +
      0.00005011 * exp (-0.139 * (length - 90)))
  let spectralPrice := sprintSwitchedRadiusFactor ^ 2 *
    (0.002331662 * exp (-0.105 * (length - 90)) + centralSwitchedHighPrice length)
  have smoothed : compensation * sprintTailSwitchedSmoothCore lower radius ≤
      principalPrice * unit + spectralPrice * unit := by
    rw [decomposition, mul_add]
    exact add_le_add wholePrincipal spectral
  calc
    _ ≤ compensation * sprintTailSwitchedSmoothCore lower radius := centralSwitched_core_le_smooth lower
    _ ≤ principalPrice * unit + spectralPrice * unit := smoothed
    _ = (principalPrice + spectralPrice) * unit := by ring
    _ ≤ centralSwitchedPrice length * unit :=
      mul_le_mul_of_nonneg_right (centralSwitched_price_from_components lower) unitNN
    _ = _ := by unfold unit switchedPilotTailScale; ring

theorem centralSwitched_core_le_price_of_volume_and_radial [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N)
    (radial : let length := log (N : ℝ)
      sprintTailSwitchedRawWide length ≤ (0.27629 - 1.345 / length) + centralSwitchedLongRawFee length) :
    let length := log (N : ℝ)
    switchedCoreScore N ⌊switchedRadius length⌋₊ ≤ centralSwitchedPrice length *
      (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N) :=
  centralSwitched_core_le_price_of_analytic_inputs lower volumeLower
    (fun _ large => centralHarmonicPrefix_low_defect_ge large) radial

#print axioms centralSwitched_core_le_price_of_analytic_inputs
#print axioms centralSwitched_core_le_price_of_volume_and_radial

end

end UnifiedSievePilot
