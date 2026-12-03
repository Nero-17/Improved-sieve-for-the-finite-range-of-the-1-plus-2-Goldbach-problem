import RowAssembly
import SprintTailComparison
import SprintTailSwitchedRadius
import SprintTailSwitchedRadial
import SprintTailSwitchedEuler
import SprintTailSwitchedHighRaw

namespace UnifiedSievePilot

noncomputable section

/-- Original-radius principal price before replacing the Euler and Mertens
corrections by their decaying upper bound. -/
def sprintSwitchedOldRadialPrice (length : ℝ) : ℝ :=
  sprintSwitchedRadialUncorrected length * sprintSwitchedEulerCorrection length /
    (1 - max (sprintSwitchedMertensAnchor * sprintSwitchedMertensShape length) 0.000222) +
    1 / (10 : ℝ) ^ 58

/-- Match the original paper's normalization so the old physical principal
bound can be transported without repeating the radial calculation. -/
theorem sprintSwitchedOldRadialPrice_eq {length : ℝ} (lengthPositive : 0 < length) :
    sprintSwitchedOldRadialPrice length =
      (1.78108 * (3 / 32) * length * sprintSwitchedEulerCorrection length) /
        ((1 - max (2 * Real.exp (-((3 / 32) * length) / 2) / ((3 / 32) * length)) 0.000222) *
          ((19 / 80) * length - 1.465)) * (0.27629 - 1.345 / length) + (10 : ℝ)⁻¹ ^ 58 := by
  have exponential : Real.exp (135 / 32) * Real.exp ((3 / 64) * (length - 90)) =
      Real.exp ((3 / 64) * length) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have mertens : sprintSwitchedMertensAnchor * sprintSwitchedMertensShape length =
      2 * Real.exp (-((3 / 32) * length) / 2) / ((3 / 32) * length) := by
    rw [show -((3 / 32 : ℝ) * length) / 2 = -((3 / 64) * length) by ring, Real.exp_neg]
    unfold sprintSwitchedMertensAnchor sprintSwitchedMertensShape
    rw [← exponential]
    field_simp [(Real.exp_pos _).ne', lengthPositive.ne']
    <;> ring
  have adjustLength : length * (0.27629 - 1.345 / length) = 0.27629 * length - 1.345 := by
    field_simp [lengthPositive.ne'] <;> ring
  have adjustPower : (1 : ℝ) / (10 : ℝ) ^ 58 = (10 : ℝ)⁻¹ ^ 58 := by rw [one_div, inv_pow]
  unfold sprintSwitchedOldRadialPrice sprintSwitchedRadialUncorrected
  rw [mertens, adjustPower]
  rw [← adjustLength, show (0.2375 : ℝ) = 19 / 80 by norm_num]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem sprintSwitchedOldRadialPrice_le {length : ℝ} (lengthLower : 90 ≤ length) :
    sprintSwitchedOldRadialPrice length ≤ sprintTailRadial length +
      0.000546 / Real.exp ((3 / 32) * (length - 90)) +
      (0.000647 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) + 1 / (10 : ℝ) ^ 58 := by
  have result := add_le_add (sprintSwitchedRadialMajorant lengthLower
    (sprintSwitchedEulerCorrection_le lengthLower)) (le_refl ((1 : ℝ) / 10 ^ 58))
  have core : sprintSwitchedRadialUncorrected length / (1 - 0.000222) =
      sprintTailRadial length := by
    unfold sprintSwitchedRadialUncorrected sprintTailRadial
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have shape : (0.000647 : ℝ) * sprintSwitchedMertensShape length =
      (0.000647 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) := by
    unfold sprintSwitchedMertensShape
    ring
  unfold sprintSwitchedOldRadialPrice
  rw [core, shape] at result
  exact result

/-- Connect the original-radius principal and nonprincipal prices to the
actual moving sieve, provided its physical terms obey the R015 transfer. -/
theorem sprintSwitched_bound_of_radiusTransfer {N : ℕ} {principal spectrum reserve : ℝ}
    (lengthLower : 90 ≤ Real.log (N : ℝ))
    (physicalTransfer : actualSwitchedScore N ≤
      (sprintSwitchedRadiusFactor * principal + sprintSwitchedRadiusFactor ^ 2 * spectrum + reserve) *
        sieveScale N)
    (reserveUpper : reserve ≤ 0.0000000006 + 1 / (10 : ℝ) ^ 18)
    (totalAtFreeze : principal + spectrum ≤ 0.208379628530)
    (principalBound : principal ≤ sprintTailRadial (Real.log (N : ℝ)) +
      0.000546 / Real.exp ((3 / 32) * (Real.log (N : ℝ) - 90)) +
      (0.000647 * 90) / (Real.log (N : ℝ) * Real.exp ((3 / 64) * (Real.log (N : ℝ) - 90))) +
      1 / (10 : ℝ) ^ 58)
    (spectrumBound : spectrum ≤ 0.004671 / Real.exp (0.0141 * (Real.log (N : ℝ) - 90)) +
      0.005212 / Real.exp (0.105 * (Real.log (N : ℝ) - 90))) :
    actualSwitchedScore N ≤ sprintTailSwitchedExponential (Real.log (N : ℝ)) * sieveScale N := by
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by
    rintro rfl
    norm_num at lengthLower)
  have scaleNonneg := (sieveScale_pos NPositive).le
  have expAtLeastOne {rate : ℝ} (rateNonneg : 0 ≤ rate) :
      1 ≤ Real.exp (rate * (Real.log (N : ℝ) - 90)) := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (mul_nonneg rateNonneg (sub_nonneg.mpr lengthLower))
  have firstBand : (0.004671 : ℝ) / Real.exp (0.0141 * (Real.log (N : ℝ) - 90)) ≤ 0.004671 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [expAtLeastOne (by norm_num : (0 : ℝ) ≤ 0.0141)]
  have secondBand : (0.005212 : ℝ) / Real.exp (0.105 * (Real.log (N : ℝ) - 90)) ≤ 0.005212 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [expAtLeastOne (by norm_num : (0 : ℝ) ≤ 0.105)]
  have spectrumAtFreeze : spectrum ≤ 0.009883 := by
    linarith only [spectrumBound, firstBand, secondBand]
  have corrected := sprintSwitched_radiusAllowance totalAtFreeze spectrumAtFreeze
  have radial := sprintSwitchedRadialCompression lengthLower
  have additive : (1 : ℝ) / (10 : ℝ) ^ 58 + 0.000046381 +
      (0.0000000006 + 1 / (10 : ℝ) ^ 18) ≤ 0.000046382 := by norm_num
  apply physicalTransfer.trans
  apply mul_le_mul_of_nonneg_right _ scaleNonneg
  unfold sprintTailSwitchedExponential
  linarith only [corrected, principalBound, spectrumBound, radial, reserveUpper, additive]

#print axioms sprintSwitched_bound_of_radiusTransfer

/-- The tail needs only the original-radius price for each term and the
physical radius transfer. The combined cap at the freeze is automatic. -/
theorem sprintTailSwitched_bound_of_originalPrices {N : ℕ} {principal spectrum reserve : ℝ}
    (lengthLower : 280 ≤ Real.log (N : ℝ))
    (physicalTransfer : actualSwitchedScore N ≤
      (sprintSwitchedRadiusFactor * principal + sprintSwitchedRadiusFactor ^ 2 * spectrum + reserve) *
        sieveScale N)
    (reserveUpper : reserve ≤ 0.0000000006 + 1 / (10 : ℝ) ^ 18)
    (principalBound : principal ≤ sprintSwitchedOldRadialPrice (Real.log (N : ℝ)))
    (spectrumBound : spectrum ≤ 0.004671 / Real.exp (0.0141 * (Real.log (N : ℝ) - 90)) +
      0.005212 / Real.exp (0.105 * (Real.log (N : ℝ) - 90))) :
    actualSwitchedScore N ≤ sprintTailSwitchedExponential (Real.log (N : ℝ)) * sieveScale N := by
  let length := Real.log (N : ℝ)
  change 280 ≤ length at lengthLower
  have afterFreeze : 90 ≤ length := by linarith only [lengthLower]
  have principalPrice := principalBound.trans (sprintSwitchedOldRadialPrice_le afterFreeze)
  apply sprintSwitched_bound_of_radiusTransfer afterFreeze physicalTransfer reserveUpper _ principalPrice spectrumBound
  have base : sprintTailRadial length ≤ 0.1974 := by
    unfold sprintTailRadial
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < (1 - 0.000222) * (0.2375 * length - 1.465) by
      linarith only [afterFreeze])).2
    linarith only [afterFreeze]
  have exponentialGeOne {rate : ℝ} (rateNonneg : 0 ≤ rate) : 1 ≤ Real.exp (rate * (length - 90)) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg rateNonneg (sub_nonneg.mpr afterFreeze))
  have correction : (0.000546 : ℝ) / Real.exp ((3 / 32) * (length - 90)) ≤ 0.000546 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [exponentialGeOne (by norm_num : (0 : ℝ) ≤ 3 / 32)]
  have lengthPos : 0 < length := by linarith only [afterFreeze]
  have mertens : (0.000647 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) ≤ 0.000647 := by
    apply (div_le_iff₀ (mul_pos lengthPos (Real.exp_pos _))).2
    nlinarith only [afterFreeze, mul_le_mul_of_nonneg_left
      (exponentialGeOne (by norm_num : (0 : ℝ) ≤ 3 / 64)) lengthPos.le]
  have slowExp : 2 ≤ Real.exp (0.0141 * (length - 90)) := by
    have nonneg : 0 ≤ 0.0141 * (length - 90) := mul_nonneg (by norm_num) (sub_nonneg.mpr afterFreeze)
    have series := Real.sum_le_exp_of_nonneg nonneg 2
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    convert (show (2 : ℝ) ≤ Real.exp (141 / 10000 * (length - 90)) by
      linarith only [lengthLower, series]) using 1 <;> norm_num
  have slow : (0.004671 : ℝ) / Real.exp (0.0141 * (length - 90)) ≤ 0.004671 / 2 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [slowExp]
  have fast : (0.005212 : ℝ) / Real.exp (0.105 * (length - 90)) ≤ 0.005212 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [exponentialGeOne (by norm_num : (0 : ℝ) ≤ 0.105)]
  change principal ≤ sprintTailRadial length +
    0.000546 / Real.exp ((3 / 32) * (length - 90)) +
    (0.000647 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) + 1 / (10 : ℝ) ^ 58 at principalPrice
  change spectrum ≤ (0.004671 : ℝ) / Real.exp (0.0141 * (length - 90)) +
    0.005212 / Real.exp (0.105 * (length - 90)) at spectrumBound
  linarith only [principalPrice, base, correction, mertens, spectrumBound, slow, fast]

#print axioms sprintTailSwitched_bound_of_originalPrices

/-- Match the old normalized band prices at the freeze at 90 to the final
two terms in the tail. This uses the exact affine high-band envelope. -/
theorem sprintTailSwitched_spectrum_of_originalBands {length spectrum low high : ℝ}
    (lengthLower : 280 ≤ length) (split : spectrum ≤ low + high)
    (lowBound : low ≤ 0.002331662 * Real.exp (-0.105 * (length - 90)))
    (highBound : high ≤ 0.006765 * (1 + 0.0103 * (length - 90)) *
      ((1 + (length - 90) / 90) / (1 + 0.0119 * (length - 90))) ^ 2 /
        Real.exp (0.0216 * (length - 90))) :
    spectrum ≤ 0.004671 / Real.exp (0.0141 * (length - 90)) +
      0.005212 / Real.exp (0.105 * (length - 90)) := by
  have highCompressed := sprintTailSwitchedHighRaw_le_of_factor
    (offset := length - 90) (factor := 1) (by linarith only [lengthLower]) (le_refl _)
  rw [mul_one] at highCompressed
  rw [show -0.105 * (length - 90) = -(0.105 * (length - 90)) by ring, Real.exp_neg,
    ← div_eq_mul_inv] at lowBound
  have lowCompressed := lowBound.trans (show _ ≤ 0.005212 / Real.exp (0.105 * (length - 90)) from
    div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  calc
    _ ≤ low + high := split
    _ = high + low := add_comm _ _
    _ ≤ _ := add_le_add (highBound.trans highCompressed) lowCompressed

#print axioms sprintTailSwitched_spectrum_of_originalBands

end

end UnifiedSievePilot
