import SprintTailSwitchedPrincipalRaw
import SprintCentralSwitchedNormalizer

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.MiddleRevised

noncomputable section

/-- The historical radial estimate, after the true moving G₇ and physical
volume are substituted, charges just one radius factor. -/
theorem centralSwitched_principal_le_of_volume {N : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (volumeLower : let length := log (N : ℝ)
      2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤ (5 / 16) * switchedAllActiveTailVolume N) :
    let length := log (N : ℝ)
    upperSwitchSelbergCompensation length * (sprintTailSwitchedLegacyPrincipalPart lower ⌊switchedRadius length⌋₊).re ≤
      (sprintSwitchedRadiusFactor * (upperSwitchPrincipalNormalizer length * sprintTailSwitchedRawWide length)) *
        (ordinaryHeadVolume N * switchedPilotTailScale N) := by
  intro length
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let volume := switchedAllActiveTailVolume N
  let twin := UpperProduct.infiniteTwinProduct
  let coefficient := 5 / (32 * twin)
  let shift := 0.2375 * length - 1.465
  let raw := sprintTailSwitchedRawWide length
  let compensation := upperSwitchSelbergCompensation length
  have compensationNN : 0 ≤ compensation := upperSwitchSelbergCompensation_nonneg length
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthPos : 0 < length := by dsimp [length]; linarith only [lower]
  have shortPos : 0 < (3 / 32) * length := by positivity
  have shiftPos : 0 < shift := by dsimp [shift,length]; linarith only [lower]
  have twinPos : 0 < twin := Manuscript.oddPrime_product_pos
  have coefficientPos : 0 < coefficient := by unfold coefficient; positivity
  have errorPos : 0 < 1 - upperSwitchEulerError length := by linarith only [upperSwitchEulerError_le lower]
  have volumePos : 0 < volume := by
    have boundPositive : 0 < 2 * exp (-eulerMascheroniConstant) * twin * (1 - upperSwitchEulerError length) /
        ((3 / 32) * length) := by positivity
    exact pos_of_mul_pos_right (boundPositive.trans_le volumeLower) (by norm_num)
  obtain ⟨cutoff, radiusAbove⟩ := sprintSwitched_geometry (show (42 : ℝ) ≤ length by dsimp [length]; linarith only [lower])
  have radiusLower : 7 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos _).le).mpr
    (by exact_mod_cast cutoff.le.trans radiusAbove)
  have radiusBelow : (radius : ℝ) < exp ((31 / 96) * length) := by
    refine (Nat.floor_le (switchedRadius_pos _).le).trans_lt ?_
    convert switchedRadius_lt_longGate lengthPos using 1 <;> ring_nf
  have massLower : coefficient * (log (switchedRadius length) + 2.535) ≤ mass :=
    centralSwitched_actualGSeven_lower lower
  have massPos : 0 < mass := (mul_pos coefficientPos
    (by rw [sprintSwitched_actualRadiusLog]
        linarith only [lower, sprintSwitched_logRadiusLoss_le lower])).trans_le massLower
  have rawNonnegative : 0 ≤ raw := sprintTailSwitched_rawWide_nonneg (N := N) lower number radiusBelow
  let volumeShift := exp (-eulerMascheroniConstant) *
    ((1 - upperSwitchEulerError length) * shift) / ((3 / 32) * length)
  have volumeShiftPos : 0 < volumeShift := by unfold volumeShift; positivity
  have volumeShiftLe : volumeShift ≤ volume * (coefficient * shift) := by
    apply (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 5 / 16 by norm_num)).mp
    calc
      _ = (2 * exp (-eulerMascheroniConstant) * twin * (1 - upperSwitchEulerError length) /
        ((3 / 32) * length)) * (coefficient * shift) := by
          unfold coefficient volumeShift
          field_simp [shortPos.ne', twinPos.ne'] <;> ring
      _ ≤ ((5 / 16) * volume) * (coefficient * shift) :=
        mul_le_mul_of_nonneg_right volumeLower (mul_nonneg coefficientPos.le shiftPos.le)
      _ = _ := by ring
  have normalizedCoefficient : compensation / (volume * (coefficient * shift)) ≤ upperSwitchPrincipalNormalizer length := by
    calc
      _ ≤ compensation / volumeShift := div_le_div_of_nonneg_left compensationNN volumeShiftPos volumeShiftLe
      _ = (exp eulerMascheroniConstant * ((3 / 32) * length) * compensation) /
          ((1 - upperSwitchEulerError length) * shift) := by
            unfold volumeShift
            rw [exp_neg]
            field_simp [shortPos.ne', errorPos.ne', shiftPos.ne', (exp_pos eulerMascheroniConstant).ne'] <;> ring
      _ ≤ _ := by
        unfold upperSwitchPrincipalNormalizer
        rw [show (19 / 80 : ℝ) * length - 1.465 = shift by unfold shift; ring]
        apply div_le_div_of_nonneg_right _ (mul_nonneg errorPos.le shiftPos.le)
        have gamma := mul_le_mul_of_nonneg_right EulerGamma.exp_gamma_bounds.2.le shortPos.le
        have compensationBound : compensation ≤ upperSwitchEulerCorrection length := by
          have cutoffLarge : 2 < exp ((3 / 32) * length) := by
            linarith only [lower, add_one_le_exp ((3 / 32) * length)]
          have expLower : 1 ≤ exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) :=
            one_le_exp_iff.mpr (by positivity [sub_pos.mpr cutoffLarge])
          unfold compensation upperSwitchSelbergCompensation upperSwitchSelbergShortCutoff upperSwitchEulerCorrection
          exact div_le_div_of_nonneg_right expLower (sq_nonneg _)
        convert mul_le_mul gamma compensationBound compensationNN (by positivity : 0 ≤ 1.78108 * ((3 / 32) * length))
          using 1 <;> ring
  have priceOld : (compensation * raw / volume) / (coefficient * shift) ^ 1 ≤
      upperSwitchPrincipalNormalizer length * raw := by
    rw [pow_one]
    calc
      _ = (compensation / (volume * (coefficient * shift))) * raw := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right normalizedCoefficient rawNonnegative
  have moved := centralSwitched_normalizedTerm_le lower coefficientPos massLower
    (div_nonneg (mul_nonneg compensationNN rawNonnegative) volumePos.le) 1 priceOld
  simp only [pow_one] at moved
  have headNonnegative : 0 ≤ ordinaryHeadVolume N := by
    rw [← sprintTailSwitched_principalHeadDensity_eq N]
    exact (upperSwitchSelbergHeadDensity_pos N).le
  have unitNonnegative : 0 ≤ ordinaryHeadVolume N * switchedPilotTailScale N := by
    unfold switchedPilotTailScale
    exact mul_nonneg headNonnegative (mul_nonneg (by positivity) volumePos.le)
  calc
    _ ≤ compensation * (ordinaryHeadVolume N * ((N : ℝ) / 6 * raw / mass)) :=
      mul_le_mul_of_nonneg_left (sprintTailSwitched_legacyPrincipal_le_raw lower number radiusLower radiusBelow)
        compensationNN
    _ = (compensation * raw / volume / mass) * (ordinaryHeadVolume N * switchedPilotTailScale N) := by
      unfold switchedPilotTailScale
      change _ = (compensation * raw / volume / mass) * (ordinaryHeadVolume N * ((N : ℝ) / 6 * volume))
      field_simp [volumePos.ne', massPos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right moved unitNonnegative

#print axioms centralSwitched_principal_le_of_volume

end

end UnifiedSievePilot

