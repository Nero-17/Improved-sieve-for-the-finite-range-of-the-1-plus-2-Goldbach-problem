import SprintTailSwitchedLegacyNormalize
import SprintCentralSwitchedGSeven
import ChenSections.MiddleRevisedCentralSelbergNormalizer

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised

noncomputable section

/-- From a positive old-radius numerator bound and the Selberg lower
normalizer at the actual radius, transfer any inverse normalizer power.
The principal uses power one and the frequency terms use power two. -/
theorem centralSwitched_normalizedTerm_le {length coefficient denominator numerator price : ℝ}
    (lengthLower : 90 ≤ length) (coefficientPositive : 0 < coefficient)
    (denominatorLower : coefficient * (Real.log (switchedRadius length) + 2.535) ≤ denominator)
    (numeratorNonneg : 0 ≤ numerator) (power : ℕ)
    (oldPrice : numerator / (coefficient * (0.2375 * length - 1.465)) ^ power ≤ price) :
    numerator / denominator ^ power ≤ sprintSwitchedRadiusFactor ^ power * price := by
  have oldShift : 0 < 0.2375 * length - 1.465 := by linarith only [lengthLower]
  have newShift : 0 < Real.log (switchedRadius length) + 2.535 := by
    rw [sprintSwitched_actualRadiusLog]
    linarith only [lengthLower, sprintSwitched_logRadiusLoss_le lengthLower]
  have oldPositive := mul_pos coefficientPositive oldShift
  have newPositive := mul_pos coefficientPositive newShift
  have denominatorPositive := newPositive.trans_le denominatorLower
  have ratio : (coefficient * (0.2375 * length - 1.465)) / denominator ≤ sprintSwitchedRadiusFactor := by
    calc
      _ ≤ (coefficient * (0.2375 * length - 1.465)) /
          (coefficient * (Real.log (switchedRadius length) + 2.535)) :=
        div_le_div_of_nonneg_left oldPositive.le newPositive denominatorLower
      _ = (0.2375 * length - 1.465) / (Real.log (switchedRadius length) + 2.535) := by
        field_simp [coefficientPositive.ne', newShift.ne']
      _ ≤ _ := sprintSwitched_actualNormalizerRatio_le (by linarith only [lengthLower])
  have ratioNonneg := div_nonneg oldPositive.le denominatorPositive.le
  have oldPriceNonneg := div_nonneg numeratorNonneg (pow_nonneg oldPositive.le power)
  have factorNonneg : 0 ≤ sprintSwitchedRadiusFactor := ratioNonneg.trans ratio
  calc
    _ = (coefficient * (0.2375 * length - 1.465) / denominator) ^ power *
        (numerator / (coefficient * (0.2375 * length - 1.465)) ^ power) := by
      rw [div_pow]
      field_simp [pow_ne_zero _ oldPositive.ne', pow_ne_zero _ denominatorPositive.ne'] <;> ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ ratioNonneg ratio power) oldPrice oldPriceNonneg
      (pow_nonneg factorNonneg power)

/-- Normalize the physical transported spectrum at the current Selberg
radius. The historical coefficient price loses exactly two radius factors. -/
theorem centralSwitched_normalizer_le {N : ℕ} {anchor : ℝ}
    (anchorLower : 90 ≤ anchor) (anchorBefore : anchor ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N)
    (denominatorLower : let length := log (N : ℝ)
      let radius := ⌊switchedRadius length⌋₊
      (5 / (32 * UpperProduct.infiniteTwinProduct)) * (log (switchedRadius length) + 2.535) ≤
        switchedDivisorMass (switchedEligiblePrimes radius) radius) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    let missing := (switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList)⁻¹
    (8 * upperSwitchSelbergHeadDensity N) * length * sqrt (N : ℝ) * missing * upperSwitchSelbergCompensation length /
      (mass ^ 2 * (ordinaryHeadVolume N * switchedPilotTailScale N)) ≤
        sprintSwitchedRadiusFactor ^ 2 *
          (362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchSelbergLargeCorrection N 7 *
            upperSwitchEulerCorrection anchor /
              ((1 - upperSwitchEulerError anchor) * (log (upperSwitchSelbergLevel length) + 2.535) ^ 2)) := by
  intro length radius mass missing
  let volume := switchedAllActiveTailVolume N
  let twin := UpperProduct.infiniteTwinProduct
  let coefficient := 5 / (32 * twin)
  let shift := 0.2375 * length - 1.465
  let correction := upperSwitchSelbergLargeCorrection N 7
  let compensation := upperSwitchSelbergCompensation length
  let raw := 8 * length * (sqrt (N : ℝ) / ((N : ℝ) / 6)) * missing * compensation / volume
  let lowerVolume := 2 * exp (-eulerMascheroniConstant) * twin * (1 - upperSwitchEulerError length) /
    ((3 / 32) * length)
  let scalar := 362 * (3 / 32) * length ^ 2 * exp (-length / 2) * correction *
    upperSwitchEulerCorrection anchor / ((1 - upperSwitchEulerError anchor) * (log (upperSwitchSelbergLevel length) + 2.535) ^ 2)
  have lengthLower := anchorLower.trans anchorBefore
  have lengthPos : 0 < length := by dsimp [length]; linarith only [lengthLower]
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have numberPos : (0 : ℝ) < N := by exact_mod_cast number
  have twinPos : 0 < twin := Manuscript.oddPrime_product_pos
  have coefPos : 0 < coefficient := by unfold coefficient; positivity
  have shiftPos : 0 < shift := by dsimp [shift, length]; linarith only [lengthLower]
  have anchorError : 0 < 1 - upperSwitchEulerError anchor := by linarith only [upperSwitchEulerError_le anchorLower]
  have lengthError : 0 < 1 - upperSwitchEulerError length := by linarith only [upperSwitchEulerError_le lengthLower]
  have lowerVolumePos : 0 < lowerVolume := by unfold lowerVolume; positivity
  have volumeBound : lowerVolume / (5 / 16) ≤ volume := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 16)).mpr
    simpa only [mul_comm volume] using volumeLower
  have lowerVolumeAfter : 0 < lowerVolume / (5 / 16) := div_pos lowerVolumePos (by norm_num)
  have volumePos := lowerVolumeAfter.trans_le volumeBound
  have correctionPos : 0 < correction := upperSwitchSelbergLargeCorrection_pos N 7
  have missingBound : missing ≤ correction := sprintTailSwitched_virtualCorrection_le number
  have missingNN : 0 ≤ missing := by
    apply inv_nonneg.mpr (switchedVirtualSurvivalProduct_pos _ ?_).le
    intro p member
    exact (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (mem_filter.mp (mem_toList.mp member)).1).1
  have compensationNN : 0 ≤ compensation := upperSwitchSelbergCompensation_nonneg length
  have rawNN : 0 ≤ raw := by unfold raw; positivity
  have rootRatio : sqrt (N : ℝ) / ((N : ℝ) / 6) = 6 * exp (-length / 2) := by
    have squareRoot : sqrt (N : ℝ) = exp (length / 2) := by
      rw [sqrt_eq_rpow, rpow_def_of_pos numberPos]
      congr 1
      unfold length
      ring
    rw [squareRoot, show (N : ℝ) = exp length from (exp_log numberPos).symm, div_div_eq_mul_div,
      mul_comm (exp (length / 2)) 6, mul_div_assoc, ← exp_sub]
    congr 2
    ring
  have compensationBound : compensation ≤ upperSwitchEulerCorrection length := by
    have cutoffLarge : 2 < exp ((3 / 32) * length) := by
      linarith only [lengthLower, add_one_le_exp ((3 / 32) * length)]
    have expLower : 1 ≤ exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) :=
      one_le_exp_iff.mpr (by positivity [sub_pos.mpr cutoffLarge])
    unfold compensation upperSwitchSelbergCompensation upperSwitchSelbergShortCutoff upperSwitchEulerCorrection
    exact div_le_div_of_nonneg_right expLower (sq_nonneg _)
  have fare : compensation / (1 - upperSwitchEulerError length) ≤
      upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor) :=
    div_le_div₀ (upperSwitchEulerCorrection_bounds anchorLower).1
      (compensationBound.trans (upperSwitchEulerCorrection_le_frozen anchorLower anchorBefore)) anchorError
      (sub_le_sub_left (upperSwitchEulerError_le_frozen anchorLower anchorBefore) 1)
  let common := (3 / 32) * length ^ 2 * exp (-length / 2) * correction / shift ^ 2
  have commonNN : 0 ≤ common := by unfold common; positivity
  have oldLogShift : log (upperSwitchSelbergLevel length) + 2.535 = shift := by
    unfold upperSwitchSelbergLevel shift
    rw [log_exp]
    ring
  have atOld : raw / (coefficient * shift) ^ 2 ≤ scalar := by
    calc
      _ = (8 * length * (6 * exp (-length / 2)) * compensation) * (missing / (volume * (coefficient * shift) ^ 2)) := by
        unfold raw
        rw [rootRatio]
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ (8 * length * (6 * exp (-length / 2)) * compensation) *
          (correction / ((lowerVolume / (5 / 16)) * (coefficient * shift) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div₀ correctionPos.le missingBound (mul_pos lowerVolumeAfter (sq_pos_of_pos (mul_pos coefPos shiftPos)))
          (mul_le_mul_of_nonneg_right volumeBound (sq_nonneg _))
      _ = ((1536 / 5) * exp eulerMascheroniConstant * twin) * common * (compensation / (1 - upperSwitchEulerError length)) := by
        unfold lowerVolume coefficient common
        rw [exp_neg]
        field_simp [lengthPos.ne', twinPos.ne', shiftPos.ne', lengthError.ne', (exp_pos eulerMascheroniConstant).ne']
        ring
      _ ≤ (362 * common) * (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right upperSwitchSelbergNonprincipalConstant_le commonNN) fare
          (div_nonneg compensationNN lengthError.le) (by positivity)
      _ = scalar := by unfold common scalar; rw [oldLogShift]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have transferred := centralSwitched_normalizedTerm_le lengthLower coefPos denominatorLower rawNN 2 atOld
  rw [sprintTailSwitched_legacyHead_eq N]
  change _ ≤ sprintSwitchedRadiusFactor ^ 2 * scalar
  refine le_trans ?_ transferred
  apply le_of_eq
  unfold raw switchedPilotTailScale volume
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [(switchedPilotHeadVolume_pos N).ne']
  ring

#print axioms centralSwitched_normalizer_le

end

end UnifiedSievePilot

