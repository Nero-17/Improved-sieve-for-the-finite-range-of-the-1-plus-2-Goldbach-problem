import ChenSections.MiddleRevisedCentralFrequencyHighPhysical
import ChenSections.MiddleRevisedCentralFrequencyHighMellinCaps
import ChenSections.MiddleRevisedCentralFrequencyLowMellin

namespace ChenSections.MiddleRevised

open Finset Real MeasureTheory LowerSwitchedProofMellin

noncomputable section

theorem commonFrequency_highColumnProduct_continuous {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (r : ℕ) (character : ℕ → ℂ) : Continuous (fun y => commonFrequencyHighColumnProduct lengthLower r y character) := by
  have continuousSum (points : Finset ℕ) (weight : ℝ → ℝ) (positive : ∀ p ∈ points, 0 < p) :
      Continuous (fun y : ℝ => ∑ p ∈ points,
        (weight (log (p : ℝ)) : ℂ) * (p : ℂ) ^ (-critical y) * character p) := by
    apply continuous_finsetSum
    intro p member
    have nonzero : (p : ℂ) ≠ 0 := by exact_mod_cast (positive p member).ne'
    have powerContinuous : Continuous (fun y : ℝ => (p : ℂ) ^ (-critical y)) := by
      simp_rw [Complex.cpow_def_of_ne_zero nonzero]
      unfold critical
      fun_prop
    exact (continuous_const.mul powerContinuous).mul continuous_const
  have short := continuousSum (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp
    (fun p member => (mem_filter.mp (mem_filter.mp member).1).2.pos)
  have difference := continuousSum (commonFrequencyLongDifferencePrimes N)
    (fun x => (commonFrequencyLongWindow lengthLower).ramp x - (commonFrequencyUpperWindow lengthLower).ramp x)
    (fun p member => (mem_filter.mp (mem_filter.mp member).1).2.pos)
  have together := continuousSum ((range N).filter Nat.Prime)
    (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
    (fun p member => (mem_filter.mp member).2.pos)
  exact (short.mul difference).mul together

theorem commonFrequency_highBlockNormSum_continuous {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) :
    Continuous (commonFrequencyHighBlockNormSum lengthLower) := by
  unfold commonFrequencyHighBlockNormSum
  apply continuous_finsetSum
  intro selected _
  apply continuous_finsetSum
  intro pair _
  apply Continuous.norm
  unfold upperSwitchSelbergSpectralBlockValue
  apply continuous_const.mul
  apply continuous_finsetSum
  intro characters _
  exact continuous_const.mul (commonFrequency_highColumnProduct_continuous lengthLower pair.r (fun p =>
    upperSwitchSelbergGluedCharacter characters p))

/-- Integrate the actual high spectral blocks with their frozen pointwise majorant and ordered coefficient. -/
theorem commonFrequency_physical_high_integral_le {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    {scale offset slope : ℝ} (scaleNonneg : 0 ≤ scale) (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope)
    (pointwise : ∀ y, upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum lengthLower y ≤
      scale * (offset + slope * (log (105 * upperSwitchSelbergLevel (log (N : ℝ)) ^ 2) + log (4 + |y|)))) :
    let length := log (N : ℝ)
    let integrand (y : ℝ) := (1 / 4) *
      (‖SectionFour.QuadraticMellin.transform length (critical y)‖ / (2 * π)) *
      (upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum lengthLower y)
    Integrable integrand ∧ (∫ y : ℝ, integrand y) ≤
      scale * (0.25457 / 4) * (offset + slope * commonFrequencyHighLogMoment length) := by
  intro length integrand
  let block (y : ℝ) := upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum lengthLower y
  have blockNonneg (y : ℝ) : 0 ≤ block y := mul_nonneg (upperSwitchSelbergLargeCorrection_pos N 7).le
    (commonFrequency_highBlockNormSum_nonneg lengthLower y)
  have blockContinuous : Continuous block := continuous_const.mul (commonFrequency_highBlockNormSum_continuous lengthLower)
  have measurable : AEStronglyMeasurable (fun y =>
      (‖SectionFour.QuadraticMellin.transform length (critical y)‖ / (2 * π)) * block y) volume :=
    (((SectionFour.QuadraticMellin.continuous_transform length).norm.div_const _).mul blockContinuous).aestronglyMeasurable
  have estimate := commonFrequency_highMellin_integral_le lengthLower (mul_nonneg scaleNonneg offsetNonneg)
    (mul_nonneg scaleNonneg slopeNonneg) (commonFrequency_high_conductor_log_nonneg lengthLower) block blockNonneg measurable
    (fun y => (pointwise y).trans_eq (by ring))
  have identity (y : ℝ) : integrand y = (1 / 4 : ℝ) *
      ((‖SectionFour.QuadraticMellin.transform length (critical y)‖ / (2 * π)) * block y) := by
    unfold integrand block
    ring
  have integrable := (estimate.1.const_mul (1 / 4 : ℝ)).congr (Filter.Eventually.of_forall (fun y => (identity y).symm))
  refine ⟨integrable, ?_⟩
  simp_rw [identity]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left estimate.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  unfold commonFrequencyHighLogMoment
  ring

#print axioms commonFrequency_physical_high_integral_le

end

end ChenSections.MiddleRevised
