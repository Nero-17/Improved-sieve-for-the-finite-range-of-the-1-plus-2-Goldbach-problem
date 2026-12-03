import SprintTailSwitchedPrincipalRaw
import SprintTailSwitchedGSeven
import SprintTailSwitchedNormalizer
import SprintTailSwitchedVolume
import SprintTailPreviousHighBand
import SprintTailSwitched

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.MiddleRevised

noncomputable section

private theorem principalEulerCorrection_ge_one {length : ℝ} (lower : 90 ≤ length) :
    1 ≤ upperSwitchEulerCorrection length := by
  have hard : (2 : ℝ) < exp ((3 / 32) * length) := by
    linarith only [lower, add_one_le_exp ((3 / 32) * length)]
  have soft : (3 : ℝ) < exp ((3 / 32) * length - 1 / 80) := by
    linarith only [lower, add_one_le_exp ((3 / 32) * length - 1 / 80)]
  have gap : 0 < exp ((3 / 32) * length - 1 / 80) - 2 := by linarith only [soft]
  have deducted : 0 < 1 - 1 / (exp ((3 / 32) * length - 1 / 80) - 2) :=
    sub_pos.mpr ((div_lt_one gap).mpr (by linarith only [soft]))
  have bounded : 1 - 1 / (exp ((3 / 32) * length - 1 / 80) - 2) ≤ 1 :=
    sub_le_self _ (div_nonneg zero_le_one gap.le)
  have numerator : 1 ≤ exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) :=
    one_le_exp_iff.mpr (by positivity [sub_pos.mpr hard])
  unfold upperSwitchEulerCorrection
  apply (one_le_div (sq_pos_of_pos deducted)).mpr
  exact (show _ ≤ (1 : ℝ) ^ 2 from pow_le_pow_left₀ deducted.le bounded 2).trans
    (by simpa only [one_pow] using numerator)

/-- The historical radial estimate, after the true moving G₇ and physical
volume are substituted, charges just one radius factor. -/
theorem sprintTailSwitched_legacyPrincipal_le_price_of_raw [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (rawBound : sprintTailSwitchedRawWide (log (N : ℝ)) ≤ 0.27629 - 1.345 / log (N : ℝ)) :
    let length := log (N : ℝ)
    let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
    (sprintTailSwitchedLegacyPrincipalPart lower ⌊switchedRadius length⌋₊).re ≤
      (sprintSwitchedRadiusFactor * sprintTailPreviousPrincipal length) *
        (ordinaryHeadVolume N * switchedPilotTailScale N) := by
  intro length lower
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let volume := switchedAllActiveTailVolume N
  let twin := UpperProduct.infiniteTwinProduct
  let coefficient := 5 / (32 * twin)
  let shift := 0.2375 * length - 1.465
  let raw := sprintTailSwitchedRawWide length
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have lengthPos : 0 < length := by dsimp [length]; linarith only [tail]
  have shortPos : 0 < (3 / 32) * length := by positivity
  have shiftPos : 0 < shift := by dsimp [shift,length]; linarith only [tail]
  have twinPos : 0 < twin := Manuscript.oddPrime_product_pos
  have coefficientPos : 0 < coefficient := by unfold coefficient; positivity
  have errorPos : 0 < 1 - upperSwitchEulerError length := by linarith only [upperSwitchEulerError_le lower]
  have Mertens := sprintTailSwitched_allActiveVolume_lower tail
  change 2 * exp (-eulerMascheroniConstant) * twin * (1 - 0.000222) / ((3 / 32) * length) ≤ (5 / 16) * volume at Mertens
  have MertensLower : 2 * exp (-eulerMascheroniConstant) * twin * (1 - upperSwitchEulerError length) /
      ((3 / 32) * length) ≤ (5 / 16) * volume := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) shortPos.le).trans Mertens
    exact sub_le_sub_left (le_max_right _ _) _
  have volumePos : 0 < volume := by
    have leftPos : 0 < 2 * exp (-eulerMascheroniConstant) * twin * (1 - 0.000222) /
        ((3 / 32) * length) := by positivity
    exact pos_of_mul_pos_right (leftPos.trans_le Mertens) (by norm_num)
  obtain ⟨cutoff, radiusAbove⟩ := sprintSwitched_geometry (show (42 : ℝ) ≤ length by dsimp [length]; linarith only [tail])
  have radiusLower : 7 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos _).le).mpr
    (by exact_mod_cast cutoff.le.trans radiusAbove)
  have radiusBelow : (radius : ℝ) < exp ((31 / 96) * length) := by
    refine (Nat.floor_le (switchedRadius_pos _).le).trans_lt ?_
    convert switchedRadius_lt_longGate lengthPos using 1 <;> ring_nf
  have massLower : coefficient * (log (switchedRadius length) + 2.535) ≤ mass :=
    sprintTailSwitched_actualGSeven_lower tail
  have massPos : 0 < mass := (mul_pos coefficientPos
    (by linarith only [sprintSwitched_actualRadiusLog_tail tail])).trans_le massLower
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
        mul_le_mul_of_nonneg_right MertensLower (mul_nonneg coefficientPos.le shiftPos.le)
      _ = _ := by ring
  have normalizedCoefficient : 1 / (volume * (coefficient * shift)) ≤ upperSwitchPrincipalNormalizer length := by
    calc
      _ ≤ 1 / volumeShift := div_le_div_of_nonneg_left zero_le_one volumeShiftPos volumeShiftLe
      _ = (exp eulerMascheroniConstant * ((3 / 32) * length)) /
          ((1 - upperSwitchEulerError length) * shift) := by
            unfold volumeShift
            rw [exp_neg]
            field_simp [shortPos.ne', errorPos.ne', shiftPos.ne', (exp_pos eulerMascheroniConstant).ne'] <;> ring
      _ ≤ _ := by
        unfold upperSwitchPrincipalNormalizer
        rw [show (19 / 80 : ℝ) * length - 1.465 = shift by unfold shift; ring]
        apply div_le_div_of_nonneg_right _ (mul_nonneg errorPos.le shiftPos.le)
        have gamma := mul_le_mul_of_nonneg_right EulerGamma.exp_gamma_bounds.2.le shortPos.le
        have increase : 1.78108 * ((3 / 32) * length) ≤
            (1.78108 * ((3 / 32) * length)) * upperSwitchEulerCorrection length :=
          le_mul_of_one_le_right (by positivity) (principalEulerCorrection_ge_one lower)
        convert gamma.trans increase using 1 <;> ring
  have priceOld : (raw / volume) / (coefficient * shift) ^ 1 ≤
      upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) := by
    rw [pow_one]
    calc
      _ = (1 / (volume * (coefficient * shift))) * raw := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul normalizedCoefficient rawBound rawNonnegative (upperSwitchPrincipalNormalizer_bounds lower).1
  have pricePrevious : upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) ≤
      sprintTailPreviousPrincipal length := by
    have normalizedPrice : upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) ≤
        sprintSwitchedOldRadialPrice length := by
      rw [sprintSwitchedOldRadialPrice_eq lengthPos]
      unfold upperSwitchPrincipalNormalizer upperSwitchEulerError upperSwitchEulerCorrection sprintSwitchedEulerCorrection
      exact le_add_of_nonneg_right (by positivity)
    have price := normalizedPrice.trans (sprintSwitchedOldRadialPrice_le lower)
    convert price using 1
    unfold sprintTailPreviousPrincipal
    simp only [exp_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  have moved := sprintTailSwitched_normalizedTerm_le tail coefficientPos massLower
    (div_nonneg rawNonnegative volumePos.le) 1 (priceOld.trans pricePrevious)
  simp only [pow_one] at moved
  have headNonnegative : 0 ≤ ordinaryHeadVolume N := by
    rw [← sprintTailSwitched_principalHeadDensity_eq N]
    exact (upperSwitchSelbergHeadDensity_pos N).le
  have unitNonnegative : 0 ≤ ordinaryHeadVolume N * switchedPilotTailScale N := by
    unfold switchedPilotTailScale
    exact mul_nonneg headNonnegative (mul_nonneg (by positivity) volumePos.le)
  calc
    _ ≤ ordinaryHeadVolume N * ((N : ℝ) / 6 * raw / mass) :=
      sprintTailSwitched_legacyPrincipal_le_raw lower number radiusLower radiusBelow
    _ = (raw / volume / mass) * (ordinaryHeadVolume N * switchedPilotTailScale N) := by
      unfold switchedPilotTailScale
      change _ = (raw / volume / mass) * (ordinaryHeadVolume N * ((N : ℝ) / 6 * volume))
      field_simp [volumePos.ne', massPos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right moved unitNonnegative

#print axioms sprintTailSwitched_legacyPrincipal_le_price_of_raw

end

end UnifiedSievePilot
