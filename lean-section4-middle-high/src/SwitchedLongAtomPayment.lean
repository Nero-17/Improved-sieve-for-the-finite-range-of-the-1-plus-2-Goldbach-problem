import SwitchedLongRampAssembly
import SwitchedLongDirectCutoff

namespace UnifiedSievePilot

open Real Finset Set

noncomputable section

/-- The unnormalized switched principal long-column atom above a fixed short prime. -/
def switchedPilotLongAtom (length short : ℝ) : ℝ :=
  let cap := max ((65 / 192) * length) (length - short - (31 / 96) * length)
  (3 * length / 2) * switchedRadialShortMark length short *
    pilotLongRampedPrimeColumns length (length - short)
      ((31 / 96) * length) ((65 / 192) * length) cap
      ((31 / 96) * length) ((65 / 192) * length) cap

theorem switchedPilotLongAtom_le {firstError secondError : ℝ}
    (windows : SwitchedLongPrimeWindowBounds firstError secondError)
    {length short : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) :
    let mean := (firstError + secondError) / 2
    switchedPilotLongAtom length short ≤ switchedRadialFrozenKernel length short +
      10.372 * (2 * mean * switchedLongCompanion short + mean ^ 2) := by
  dsimp only
  let cap := max ((65 / 192) * length) (length - short - (31 / 96) * length)
  let mean := (firstError + secondError) / 2
  have positive : 0 < length := by linarith only [lengthLower]
  have capLower : (65 / 192) * length ≤ cap := le_max_left _ _
  have capCover : length - short ≤ cap + (31 / 96) * length := by
    have := le_max_right ((65 / 192) * length) (length - short - (31 / 96) * length)
    linarith only [this]
  have markNonneg := switchedRadialShortMark_nonneg length short
  have markLeOne : switchedRadialShortMark length short ≤ 1 := by
    unfold switchedRadialShortMark longColumnLowerRamp
    have h : 0 ≤ min 1 (max 0 ((short / length - 31 / 96) / (65 / 192 - 31 / 96))) :=
      le_min zero_le_one (le_max_left _ _)
    linarith only [h]
  have factorNonneg : 0 ≤ (3 * length / 2) * switchedRadialShortMark length short := by positivity
  have chargeNonneg : 0 ≤ 2 * mean * switchedLongCompanion short + mean ^ 2 := by
    have meanNonneg : 0 ≤ mean := div_nonneg (add_nonneg windows.first_nonneg windows.second_nonneg) (by norm_num)
    have companionNonneg := switchedLongCompanion_nonnegative short
    positivity
  have factorBound : (3 * length / 2) * switchedRadialShortMark length short * (4 / 27) ≤ 10.372 := by
    have markBound := mul_le_mul_of_nonneg_left markLeOne (show 0 ≤ 3 * length / 2 by positivity)
    have upper := mul_le_mul_of_nonneg_right markBound (show 0 ≤ (4 / 27 : ℝ) by norm_num)
    linarith only [upper, lengthUpper]
  have ramp := switchedPilot_rampedLongColumns_le windows lengthLower lengthUpper shortLower capLower capCover
  have scaled := mul_le_mul_of_nonneg_left ramp factorNonneg
  have continuity := switchedRadialFrozenKernel_eq_longGateMean lengthLower lengthUpper shortLower capLower capCover
  have payment := mul_le_mul_of_nonneg_right factorBound chargeNonneg
  unfold switchedPilotLongAtom
  change (3 * length / 2) * switchedRadialShortMark length short *
    pilotLongRampedPrimeColumns length (length - short) ((31 / 96) * length) ((65 / 192) * length) cap
      ((31 / 96) * length) ((65 / 192) * length) cap ≤ _
  rw [mul_add, ← continuity, ← mul_assoc] at scaled
  exact scaled.trans (add_le_add le_rfl payment)

private theorem switchedPilotLongCompanion_atom_cap {short : ℝ}
    (above : (3 / 32 : ℝ) * 46.43 ≤ short) :
    switchedLongCompanion short ≤ 0.5922 := by
  have order := switchedLongCompanion_antitone above
  unfold switchedLongCompanion at order
  rw [max_eq_right (by norm_num :
    (31 / 96) * (46.67 : ℝ) ≤ (1 - 31 / 96) * 46.67 - (3 / 32) * 46.43)] at order
  exact order.trans switchedPilot_longCompanionLog

theorem switchedPilotLongAtom_cap {firstError secondError : ℝ}
    (windows : SwitchedLongPrimeWindowBounds firstError secondError)
    {length short : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) :
    let mean := (firstError + secondError) / 2
    switchedPilotLongAtom length short ≤ 0.326553 + 10.372 * (2 * mean * 0.5922 + mean ^ 2) := by
  dsimp only
  let mean := (firstError + secondError) / 2
  have continuous := (switchedRadialFrozenKernel_le_sharp_lower lengthLower lengthUpper shortLower).trans
    switchedPilot_longAtomContinuousCap
  have meanNonneg : 0 ≤ mean := div_nonneg (add_nonneg windows.first_nonneg windows.second_nonneg) (by norm_num)
  have inner := add_le_add (mul_le_mul_of_nonneg_left (switchedPilotLongCompanion_atom_cap shortLower)
    (show 0 ≤ 2 * mean by positivity)) (le_refl (mean ^ 2))
  exact (switchedPilotLongAtom_le windows lengthLower lengthUpper shortLower).trans
    (add_le_add continuous (mul_le_mul_of_nonneg_left inner (by norm_num)))

theorem switchedPilotCollisionFactor_one_le {length : ℝ} {q : ℕ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (above : exp ((3 / 32 : ℝ) * length) < (q : ℝ)) :
    1 ≤ switchedCollisionFactor ⌊switchedRadius length⌋₊ q := by
  let rad := ⌊switchedRadius length⌋₊
  let total := switchedDivisorMass (switchedEligiblePrimes rad) rad
  obtain ⟨radiusLower, _, cutoffLower, _⟩ := switched_pilot_geometry lengthLower lengthUpper
  have aboveCutoff : exp (3 * length / 32) < (q : ℝ) := by convert above using 2 <;> ring
  have qLarge : (77 : ℝ) < q := cutoffLower.trans aboveCutoff
  have radiusNat : 689 ≤ rad := (Nat.le_floor_iff (switchedRadius_pos length).le).mpr radiusLower.le
  have totalLarge : 2.14905 < total := switchedPilot_divisorMass_lower radiusNat
  change 1 ≤ if q ≤ rad then (1 - 1 / (((q : ℝ) - 2) * total))⁻¹ ^ 2 else 1
  split
  · let denominator := ((q : ℝ) - 2) * total
    have denominatorLarge : 1 < denominator := by
      have baseProduct := mul_le_mul (show (75 : ℝ) ≤ (q : ℝ) - 2 by linarith only [qLarge])
        totalLarge.le (by norm_num) (by linarith only [qLarge])
      change _ < ((q : ℝ) - 2) * total
      convert (show (1 : ℝ) < 75 * 2.14905 by norm_num).trans_le baseProduct using 1 <;> ring
    have basePositive : 0 < 1 - 1 / denominator :=
      sub_pos.mpr ((div_lt_one (by linarith only [denominatorLarge])).mpr denominatorLarge)
    have baseLe : 1 - 1 / denominator ≤ 1 :=
      sub_le_self _ (by have : 0 ≤ denominator := le_trans zero_le_one denominatorLarge.le; positivity)
    have inverse := (inv_le_inv₀ zero_lt_one basePositive).mpr baseLe
    rw [inv_one] at inverse
    exact le_trans (by norm_num : (1 : ℝ) ≤ 1 ^ 2) (pow_le_pow_left₀ zero_le_one inverse 2)
  · norm_num

#print axioms switchedPilotLongAtom_le
#print axioms switchedPilotLongAtom_cap
#print axioms switchedPilotCollisionFactor_one_le

end

end UnifiedSievePilot
