import SprintTailSwitchedTailSpectrum
import SprintTailSwitchedLegacyDecompose
import SprintTailSwitchedSmoothCollision
import SprintCentralSieveSwitchBudget
import SprintTailSwitchedOmitted

namespace UnifiedSievePilot

open Real ChenSections

set_option maxRecDepth 4096

/-- Charge the actual switched score, including the exact smooth collision
reserve, from its positive principal bound and the proved spectral tails. -/
theorem sprintTailSwitched_actual_le_of_legacyPrincipal [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (principal : let length := log (N : ℝ)
      let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
      (sprintTailSwitchedLegacyPrincipalPart lower ⌊switchedRadius length⌋₊).re ≤
        (sprintSwitchedRadiusFactor * sprintTailPreviousPrincipal length) *
          (ordinaryHeadVolume N * switchedPilotTailScale N)) :
    actualSwitchedScore N ≤ (sprintTailPreviousSwitch (log (N : ℝ)) + 0.00000004) * sieveScale N := by
  let length := log (N : ℝ)
  let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
  let radius := ⌊switchedRadius length⌋₊
  let unit := ordinaryHeadVolume N * switchedPilotTailScale N
  let price := sprintSwitchedRadiusFactor * sprintTailPreviousPrincipal length +
    sprintSwitchedRadiusFactor ^ 2 * sprintTailPreviousSpectrum length
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have lengthPos : 0 < length := by dsimp [length]; linarith only [tail]
  obtain ⟨cutoff, radiusAbove⟩ := sprintSwitched_geometry (show (42 : ℝ) ≤ length by dsimp [length]; linarith only [tail])
  have radiusLower : 7 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos _).le).mpr
    (by exact_mod_cast cutoff.le.trans radiusAbove)
  have radiusBelow : (radius : ℝ) < exp ((31 / 96) * length) := by
    refine (Nat.floor_le (switchedRadius_pos _).le).trans_lt ?_
    convert switchedRadius_lt_longGate lengthPos using 1 <;> ring_nf
  have spectrum := (Complex.re_le_norm (sprintTailSwitchedLegacySpectralPart lower radius)).trans
    (sprintTailSwitched_spectralPart_le tail)
  have decomposition := congrArg Complex.re (sprintTailSwitched_smoothCore_eq_legacyParts lower number radiusLower radiusBelow)
  simp only [Complex.ofReal_re, Complex.add_re] at decomposition
  have smooth : sprintTailSwitchedSmoothCore lower radius ≤ price * unit := by
    unfold price
    rw [decomposition, add_mul]
    exact add_le_add principal spectrum
  obtain ⟨priceNN, priceUpper⟩ := sprintTailPreviousCorePrice_bounds tail
  have priceSmall : price ≤ 1 / 5 := by
    have margin := sprintTailPreviousHighBand_margin_normalized (distributionError := 0) tail
      (by rw [mul_zero]; norm_num)
    unfold sprintTailPreviousSwitch at margin
    change (0.0016 : ℝ) < 0.1992602454 - 0 -
      (price + (0.0000000006 + 1 / (10 : ℝ) ^ 18)) at margin
    have reserve : (0 : ℝ) ≤ 0.0000000006 + 1 / (10 : ℝ) ^ 18 := by positivity
    linarith only [margin, reserve]
  have chargeNN : 0 ≤ price + 0.00000004 := by linarith only [priceNN]
  have chargeUpper : price + 0.00000004 ≤ 2 / 5 := by linarith only [priceSmall]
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
  have core : switchedCoreScore N radius ≤ (price + 0.00000004) * unit := by
    calc
      _ ≤ (1 + 1 / 10000000 : ℝ) * sprintTailSwitchedSmoothCore lower radius :=
        sprintTailSwitched_tail_core_le_smooth tail
      _ ≤ (1 + 1 / 10000000 : ℝ) * (price * unit) := mul_le_mul_of_nonneg_left smooth (by norm_num)
      _ = ((1 + 1 / 10000000 : ℝ) * price) * unit := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [priceUpper]) unitNN
  have unitEq : unit = (N : ℝ) / 6 * ordinaryHeadVolume N * switchedAllActiveTailVolume N := by
    unfold unit switchedPilotTailScale
    ring
  rw [unitEq] at core
  have physical := central_switched_physical_budget lower chargeNN chargeUpper core
  have refund := mul_le_mul_of_nonneg_right (sprintTailSwitched_omittedReserve tail (switchedRadius length))
    (sieveScale_pos number).le
  unfold sampleOmittedRefund at physical
  calc
    _ ≤ _ := physical.trans (add_le_add (le_refl _) refund)
    _ = _ := by unfold sprintTailPreviousSwitch price length; ring

#print axioms sprintTailSwitched_actual_le_of_legacyPrincipal

end UnifiedSievePilot
