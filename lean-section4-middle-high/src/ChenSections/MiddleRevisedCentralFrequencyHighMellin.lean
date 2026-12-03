import ChenSections.MiddleRevisedCentralFrequencyKernel
import ChenSections.MiddleRevisedCentralPoissonLogMoment

namespace ChenSections.MiddleRevised

open MeasureTheory Real

noncomputable section

theorem commonFrequency_zero_density_integral : Integrable (r009PoissonMellinDensity 0) ∧
    (∫ y : ℝ, r009PoissonMellinDensity 0 y) = (1 + 4 / sqrt 3) / 13 := by
  have rootPos : 0 < sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have halfPos : (0 : ℝ) < 5 / 2 := by norm_num
  have scaled {width : ℝ} (positive : 0 < width) (height : ℝ) :
      poissonMellinDensity width 0 height = (1 / (2 * width)) * normalizedPoissonDensity width height := by
    simp only [poissonMellinDensity, zero_mul, exp_zero, normalizedPoissonDensity]
    field_simp [pi_ne_zero, positive.ne', (show 0 < height ^ 2 + width ^ 2 by positivity).ne']
  let firstWeight : ℝ := (8 / 13) * (1 / (2 * sqrt 3))
  let secondWeight : ℝ := (5 / 13) * (1 / (2 * (5 / 2 : ℝ)))
  have density (height : ℝ) : r009PoissonMellinDensity 0 height =
      firstWeight * normalizedPoissonDensity (sqrt 3) height + secondWeight * normalizedPoissonDensity (5 / 2) height := by
    unfold r009PoissonMellinDensity firstWeight secondWeight
    rw [scaled rootPos, scaled halfPos]
    ring
  have first := (normalizedPoissonDensity_integrable rootPos).const_mul firstWeight
  have second := (normalizedPoissonDensity_integrable halfPos).const_mul secondWeight
  refine ⟨(first.add second).congr (Filter.Eventually.of_forall (fun y => (density y).symm)), ?_⟩
  simp_rw [density]
  rw [integral_add first second, integral_const_mul, integral_const_mul,
    normalizedPoissonDensity_integral rootPos, normalizedPoissonDensity_integral halfPos, mul_one, mul_one]
  unfold firstWeight secondWeight
  field_simp [rootPos.ne']
  ring

/-- The weighted high-frequency integral of a pointwise affine logarithmic majorant. -/
theorem commonFrequency_highMellin_integral_le {length offset slope ell : ℝ} (lengthLower : 90 ≤ length)
    (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope) (ellNonneg : 0 ≤ ell)
    (column : ℝ → ℝ) (columnNonneg : ∀ y, 0 ≤ column y)
    (measurable : AEStronglyMeasurable (fun y =>
      (‖SectionFour.QuadraticMellin.transform length (LowerSwitchedProofMellin.critical y)‖ / (2 * π)) * column y) volume)
    (columnBound : ∀ y, column y ≤ offset + slope * (ell + log (4 + |y|))) :
    let integrand (y : ℝ) :=
      (‖SectionFour.QuadraticMellin.transform length (LowerSwitchedProofMellin.critical y)‖ / (2 * π)) * column y
    Integrable integrand ∧ (∫ y : ℝ, integrand y) ≤ 0.25457 * (offset + slope * (ell + log 9.44)) := by
  intro integrand
  let density := r009PoissonMellinDensity 0
  let envelope (y : ℝ) := density y * (offset + slope * (ell + log (4 + |y|)))
  let total := (1 + 4 / sqrt (3 : ℝ)) / 13
  have observed (y : ℝ) : 0 ≤ integrand y := by
    unfold integrand
    exact mul_nonneg (by positivity) (columnNonneg y)
  have pointwise (y : ℝ) : integrand y ≤ envelope y := by
    exact mul_le_mul (commonFrequency_mellinKernel_le lengthLower y) (columnBound y) (columnNonneg y)
      ((show 0 ≤ ‖SectionFour.QuadraticMellin.transform length (LowerSwitchedProofMellin.critical y)‖ / (2 * π) by
        positivity).trans (commonFrequency_mellinKernel_le lengthLower y))
  have split (y : ℝ) : envelope y = (offset + slope * ell) * density y +
      slope * (density y * log (4 + |y|)) := by unfold envelope; ring
  have base := commonFrequency_zero_density_integral
  have moment := r009_poisson_mellin_log_height_moment_le
  have constantIntegrable := base.1.const_mul (offset + slope * ell)
  have logIntegrable := moment.1.const_mul slope
  have envelopeIntegrable : Integrable envelope :=
    (constantIntegrable.add logIntegrable).congr (Filter.Eventually.of_forall (fun y => (split y).symm))
  have integrable : Integrable integrand := envelopeIntegrable.mono' measurable
    (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (observed y)] using pointwise y))
  refine ⟨integrable, (integral_mono integrable envelopeIntegrable pointwise).trans ?_⟩
  simp_rw [split]
  rw [integral_add constantIntegrable logIntegrable, integral_const_mul, integral_const_mul]
  change (offset + slope * ell) * (∫ y : ℝ, r009PoissonMellinDensity 0 y) +
    slope * (∫ y : ℝ, r009PoissonMellinDensity 0 y * log (4 + |y|)) ≤ _
  rw [base.2]
  calc
    _ ≤ (offset + slope * ell) * total + slope * (total * log 9.44) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left moment.2 slopeNonneg)
    _ = total * (offset + slope * (ell + log 9.44)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right r009_mellin_base_mass_lt.le (by positivity)

#print axioms commonFrequency_zero_density_integral
#print axioms commonFrequency_highMellin_integral_le

end

end ChenSections.MiddleRevised
