import SprintTailComparison
import SprintTailSwitchedRadius
import RowAssembly

namespace UnifiedSievePilot

open Real

set_option maxRecDepth 4096

noncomputable section

/-- The previous post-105 frequency estimates, prior to changing the radius. -/
def sprintTailPreviousSpectrum (length : ℝ) : ℝ :=
  0.000332889 * exp (-(0.105 * (length - 105))) +
  0.003930863 * exp (-(0.0114 * (length - 105)))

/-- The positive radial bound before charging the new radius. -/
def sprintTailPreviousPrincipal (length : ℝ) : ℝ :=
  sprintTailRadial length + 0.000546 * exp (-((3 / 32) * (length - 90))) +
    (0.000647 * 90) * exp (-((3 / 64) * (length - 90))) / length + 1 / (10 : ℝ) ^ 58

def sprintTailPreviousSwitch (length : ℝ) : ℝ :=
  sprintSwitchedRadiusFactor * sprintTailPreviousPrincipal length +
    sprintSwitchedRadiusFactor ^ 2 * sprintTailPreviousSpectrum length +
    (0.0000000006 + 1 / (10 : ℝ) ^ 18)

private theorem sprintTailPreviousDecay_le {length start rate coefficient : ℝ}
    (lengthLower : 280 ≤ length) (startUpper : start ≤ 280)
    (rateNN : 0 ≤ rate) (coefficientNN : 0 ≤ coefficient) :
    coefficient * exp (-(rate * (length - start))) ≤
      coefficient / sprintTailTaylor (rate * (280 - start)) := by
  have argumentNN := mul_nonneg rateNN (sub_nonneg.mpr startUpper)
  have denominator := (sprintTailTaylor_le_exp argumentNN).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right lengthLower start) rateNN))
  rw [exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left coefficientNN (sprintTailTaylor_pos argumentNN) denominator

private theorem sprintTailPreviousDecay_div_le {length start rate coefficient : ℝ}
    (lengthLower : 280 ≤ length) (startUpper : start ≤ 280)
    (rateNN : 0 ≤ rate) (coefficientNN : 0 ≤ coefficient) :
    coefficient * exp (-(rate * (length - start))) / length ≤
      coefficient / (280 * sprintTailTaylor (rate * (280 - start))) := by
  have numeratorNN : 0 ≤ coefficient / sprintTailTaylor (rate * (280 - start)) :=
    div_nonneg coefficientNN (sprintTailTaylor_pos (mul_nonneg rateNN (sub_nonneg.mpr startUpper))).le
  calc
    _ ≤ (coefficient / sprintTailTaylor (rate * (280 - start))) / 280 :=
      div_le_div₀ numeratorNN (sprintTailPreviousDecay_le lengthLower startUpper rateNN coefficientNN)
        (by norm_num) lengthLower
    _ = _ := by rw [div_div, mul_comm (sprintTailTaylor _)]

/-- A stronger ordinary weighted error pays for the previously verified
post-105 spectrum on the entire late half-line. -/
theorem sprintTailPreviousHighBand_margin_normalized {length distributionError : ℝ}
    (lengthLower : 280 ≤ length)
    (weightedError :
      length * exp (0.0015 * (length - 108)) * distributionError ≤ 0.674) :
    (0.0016 : ℝ) < 0.1992602454 - distributionError - sprintTailPreviousSwitch length := by
  have lengthPos : 0 < length := by linarith only [lengthLower]
  have exponential := exp_pos (0.0015 * (length - 108))
  have disorder : distributionError ≤ 0.674 / (length * exp (0.0015 * (length - 108))) := by
    apply (le_div_iff₀ (mul_pos lengthPos exponential)).mpr
    simpa only [mul_comm distributionError] using weightedError
  have distributionPrice :
      distributionError ≤ (0.674 : ℝ) / (280 * sprintTailTaylor (0.0015 * (280 - 108))) := by
    refine disorder.trans ?_
    have next := sprintTailPreviousDecay_div_le (start := 108) (rate := 0.0015)
      (coefficient := 0.674) lengthLower (by norm_num) (by norm_num) (by norm_num)
    rwa [exp_neg, ← div_eq_mul_inv, div_div, mul_comm (exp _)] at next
  have principal :
      sprintTailPreviousPrincipal length ≤ sprintTailRadial 280 +
        0.000546 / sprintTailTaylor ((3 / 32) * (280 - 90)) +
        (0.000647 * 90) / (280 * sprintTailTaylor ((3 / 64) * (280 - 90))) + 1 / (10 : ℝ) ^ 58 := by
    have radial := sprintTailRadial_antitone (show (90 : ℝ) ≤ 280 by norm_num) lengthLower
    have first := sprintTailPreviousDecay_le (start := 90) (rate := 3 / 32)
      (coefficient := 0.000546) lengthLower (by norm_num) (by norm_num) (by norm_num)
    have second := sprintTailPreviousDecay_div_le (start := 90) (rate := 3 / 64)
      (coefficient := 0.000647 * 90) lengthLower (by norm_num) (by norm_num) (by norm_num)
    unfold sprintTailPreviousPrincipal
    linarith only [radial, first, second]
  have spectrum :
      sprintTailPreviousSpectrum length ≤ 0.000332889 / sprintTailTaylor (0.105 * (280 - 105)) +
        0.003930863 / sprintTailTaylor (0.0114 * (280 - 105)) := by
    have first := sprintTailPreviousDecay_le (start := 105) (rate := 0.105)
      (coefficient := 0.000332889) lengthLower (by norm_num) (by norm_num) (by norm_num)
    have second := sprintTailPreviousDecay_le (start := 105) (rate := 0.0114)
      (coefficient := 0.003930863) lengthLower (by norm_num) (by norm_num) (by norm_num)
    exact add_le_add first second
  have switchedP := mul_le_mul_of_nonneg_left principal
    (show 0 ≤ sprintSwitchedRadiusFactor by norm_num [sprintSwitchedRadiusFactor])
  have switchedS := mul_le_mul_of_nonneg_left spectrum (sq_nonneg sprintSwitchedRadiusFactor)
  unfold sprintTailPreviousSwitch
  norm_num [sprintTailTaylor, sprintTailRadial, sprintSwitchedRadiusFactor] at distributionPrice switchedP switchedS ⊢
  linarith only [distributionPrice, switchedP, switchedS]

/-- The coarser single-group distribution bound still pays for the previous
post-105 spectrum throughout the late half-line. -/
theorem sprintTailPreviousHighBand_margin_normalized_relaxed {length distributionError : ℝ}
    (lengthLower : 280 ≤ length)
    (weightedError :
      length * exp (0.0015 * (length - 108)) * distributionError ≤ 1.114) :
    (0.00038 : ℝ) < 0.1992602454 - distributionError - sprintTailPreviousSwitch length := by
  let denominator := length * exp (0.0015 * (length - 108))
  let difference := (0.440 : ℝ) / denominator
  have denominatorPos : 0 < denominator :=
    mul_pos (by linarith only [lengthLower]) (exp_pos _)
  have balance : denominator * difference = 0.440 := by
    unfold difference
    field_simp [denominatorPos.ne'] <;> ring
  have adjusted : denominator * (distributionError - difference) ≤ 0.674 := by
    change denominator * distributionError ≤ 1.114 at weightedError
    rw [mul_sub, balance]
    linarith only [weightedError]
  have sharp := sprintTailPreviousHighBand_margin_normalized lengthLower adjusted
  have differenceUpper : difference ≤ 0.00122 := by
    have next := sprintTailPreviousDecay_div_le (start := 108) (rate := 0.0015)
      (coefficient := 0.440) lengthLower (by norm_num) (by norm_num) (by norm_num)
    rw [exp_neg, ← div_eq_mul_inv, div_div, mul_comm (exp _)] at next
    exact next.trans (by norm_num [sprintTailTaylor])
  linarith only [sharp, differenceUpper]

theorem sprintTailPreviousCorePrice_bounds {length : ℝ} (lengthLower : 280 ≤ length) :
    let price := sprintSwitchedRadiusFactor * sprintTailPreviousPrincipal length +
      sprintSwitchedRadiusFactor ^ 2 * sprintTailPreviousSpectrum length
    0 ≤ price ∧ price ≤ 2 / 5 := by
  intro price
  have radialNN : 0 ≤ sprintTailRadial length := by
    unfold sprintTailRadial
    apply mul_nonneg (by norm_num)
    exact div_nonneg (by linarith only [lengthLower])
      (mul_nonneg (by norm_num) (by linarith only [lengthLower]))
  have lengthNN : 0 ≤ length := by linarith only [lengthLower]
  have radiusNN : 0 ≤ sprintSwitchedRadiusFactor := by norm_num [sprintSwitchedRadiusFactor]
  constructor
  · unfold price sprintTailPreviousPrincipal sprintTailPreviousSpectrum
    positivity
  · have cap := sprintTailPreviousHighBand_margin_normalized (distributionError := 0)
      lengthLower (by norm_num)
    change (0.0016 : ℝ) < 0.1992602454 - 0 -
      (price + (0.0000000006 + 1 / (10 : ℝ) ^ 18)) at cap
    linarith only [cap]

/-- Add the sharper distribution and the previous, transported frequency
bound on the real scales, preserving the specified statement on actual sums. -/
theorem sprintTailPreviousHighBand_margin_of_physical {N : ℕ} {distributionError : ℝ}
    (lengthLower : 280 ≤ log (N : ℝ))
    (ordinary : (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N)
    (weightedError :
      log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * distributionError ≤ 0.674)
    (switched : actualSwitchedScore N ≤ sprintTailPreviousSwitch (log (N : ℝ)) * sieveScale N) :
    (0.0016 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
  have NPos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  calc
    _ < (0.1992602454 - distributionError - sprintTailPreviousSwitch (log (N : ℝ))) * sieveScale N :=
      mul_lt_mul_of_pos_right (sprintTailPreviousHighBand_margin_normalized lengthLower weightedError)
        (sieveScale_pos NPos)
    _ ≤ _ := by rw [sub_mul]; exact sub_le_sub ordinary switched

/-- The short single-group proof also proves the manuscript's required
physical margin, with the previous spectrum and the stated reserve. -/
theorem sprintTailPreviousHighBand_margin_of_physical_relaxed
    {N : ℕ} {distributionError : ℝ} (lengthLower : 280 ≤ log (N : ℝ))
    (ordinary : (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N)
    (weightedError :
      log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * distributionError ≤ 1.114)
    (switched : actualSwitchedScore N ≤ sprintTailPreviousSwitch (log (N : ℝ)) * sieveScale N) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
  have NPos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have margin := (show (3 / 10000 : ℝ) < 0.00038 by norm_num).trans
    (sprintTailPreviousHighBand_margin_normalized_relaxed lengthLower weightedError)
  calc
    _ < (0.1992602454 - distributionError - sprintTailPreviousSwitch (log (N : ℝ))) * sieveScale N :=
      mul_lt_mul_of_pos_right margin (sieveScale_pos NPos)
    _ ≤ _ := by rw [sub_mul]; exact sub_le_sub ordinary switched

#print axioms sprintTailPreviousHighBand_margin_normalized
#print axioms sprintTailPreviousHighBand_margin_normalized_relaxed
#print axioms sprintTailPreviousHighBand_margin_of_physical
#print axioms sprintTailPreviousHighBand_margin_of_physical_relaxed

end

end UnifiedSievePilot
