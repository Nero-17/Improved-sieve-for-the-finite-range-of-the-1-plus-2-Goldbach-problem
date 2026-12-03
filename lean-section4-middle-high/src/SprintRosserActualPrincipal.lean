import SprintRosserRealModel
import SprintRosserNet
import SprintRosserScale

namespace UnifiedSievePilot

open MeasureTheory Set SprintCentralIntegral
open scoped ENNReal

noncomputable section

theorem continuousFirstRejectionMass_scale (phase : Bool) (capacity lower upper : ℝ)
    {scale : ℝ} (positive : 0 < scale) :
    continuousFirstRejectionMass phase capacity lower upper =
      ENNReal.ofReal scale⁻¹ * continuousFirstRejectionMass phase
        (capacity / scale) (lower / scale) (upper / scale) := by
  unfold continuousFirstRejectionMass
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun rank => continuousFirstRejectionAtRank_scale phase rank capacity lower upper positive)

theorem continuousFirstRejectionMass_toReal_eq_scaled (phase : Bool) (capacity : ℝ)
    {cutoff : ℝ} (positive : 0 < cutoff) :
    (continuousFirstRejectionMass phase capacity cutoff 1).toReal =
      rosserRealMass phase (capacity / cutoff) (1 / cutoff) / cutoff := by
  rw [continuousFirstRejectionMass_scale phase capacity cutoff 1 positive, div_self positive.ne',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr positive.le)]
  unfold rosserRealMass
  ring

/-- The numerical principal is the unscaled geometric ordinary principal
with exactly the paper's marked interval and reciprocal weight. -/
theorem actualContinuousRosserMass_principal (cutoff : ℝ) (positive : 0 < cutoff) :
    continuousPrincipal actualContinuousRosserMass.untested actualContinuousRosserMass.tested cutoff =
      continuousRosserNetPrincipal cutoff := by
  let integrand (mark : ℝ) :=
    (1 + rosserRealMass true ((19 / 40 - mark) / ((3 / 32) * cutoff)) (1 / cutoff) / cutoff) / mark
  have lower := continuousFirstRejectionMass_toReal_eq_scaled false ((19 / 40) / (3 / 32)) positive
  have normalizeLower : ((19 / 40 : ℝ) / (3 / 32)) / cutoff = (19 / 40) / ((3 / 32) * cutoff) :=
    div_div _ _ _
  rw [normalizeLower] at lower
  have marked (mark : ℝ) : continuousRosserMarkedPayment cutoff mark = (1 / 2) * integrand mark := by
    unfold continuousRosserMarkedPayment integrand
    rw [continuousFirstRejectionMass_toReal_eq_scaled true _ positive, div_div]
    ring
  have ordered : (3 / 32 : ℝ) ≤ 21 / 80 := by norm_num
  unfold continuousPrincipal continuousRosserNetPrincipal
  change 1 - rosserRealMass false ((19 / 40) / ((3 / 32) * cutoff)) (1 / cutoff) / cutoff -
      (1 / 2) * (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ), integrand mark) =
    1 - _ - ∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark
  simp_rw [marked]
  rw [lower, intervalIntegral.integral_of_le ordered, setIntegral_congr_set Ioc_ae_eq_Icc,
    integral_const_mul]

#print axioms actualContinuousRosserMass_principal

end

end UnifiedSievePilot
