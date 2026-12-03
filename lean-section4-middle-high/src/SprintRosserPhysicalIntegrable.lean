import SprintRosserLargestAverage

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

/-- The actual averaged response on any positive cell has a finite
reciprocal-square weighted integral. This uses the defining product average. -/
theorem normalizedRosserMeanGap_response_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (density : ℕ → ℝ) (labels : Ω → ℕ → ℝ)
    (labelsMeasurable : ∀ p, Measurable (fun sample => labels sample p))
    (primes : List ℕ) (capacity : ℝ) {left right : ℝ} (leftPositive : 0 < left) :
    IntegrableOn (fun label => if 3 * label < capacity then
      (normalizedRosserMeanGap μ density labels (capacity - label) primes).2 / label ^ 2
      else 1 / label ^ 2) (Icc left right) ∧
    IntegrableOn (fun label =>
      (normalizedRosserMeanGap μ density labels (capacity - label) primes).1 / label ^ 2)
      (Icc left right) := by
  let cell := volume.restrict (Icc left right)
  haveI : IsFiniteMeasure cell := ⟨by simp [cell, Measure.restrict_apply_univ, Real.volume_Icc]⟩
  have residualMeasurable : Measurable (fun input : ℝ × Ω => capacity - input.1) :=
    measurable_const.sub measurable_fst
  have joint := normalizedRosserFixedGap_integrable (cell.prod μ) density
    (fun input => labels input.2) (fun p => (labelsMeasurable p).comp measurable_snd)
    (fun input => capacity - input.1) residualMeasurable primes
  have reciprocal : Measurable (fun label : ℝ => (label ^ 2)⁻¹) := by fun_prop
  have bound : ∀ᵐ label ∂cell, ‖(label ^ 2)⁻¹‖ ≤ (left ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with label membership
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg label))]
    exact inv_anti₀ (pow_pos leftPositive 2) (pow_le_pow_left₀ leftPositive.le membership.1 2)
  have upper : Integrable (fun label =>
      (normalizedRosserMeanGap μ density labels (capacity - label) primes).1 / label ^ 2) cell := by
    simpa only [div_eq_mul_inv, normalizedRosserMeanGap] using
      joint.1.integral_prod_left.mul_bdd reciprocal.aestronglyMeasurable bound
  have lower : Integrable (fun label =>
      (normalizedRosserMeanGap μ density labels (capacity - label) primes).2 / label ^ 2) cell := by
    simpa only [div_eq_mul_inv, normalizedRosserMeanGap] using
      joint.2.integral_prod_left.mul_bdd reciprocal.aestronglyMeasurable bound
  have terminal : Integrable (fun label : ℝ => 1 / label ^ 2) cell := by
    simpa using (integrable_const (μ := cell) (1 : ℝ)).mul_bdd reciprocal.aestronglyMeasurable bound
  have passes : MeasurableSet {label : ℝ | 3 * label < capacity} :=
    measurableSet_lt (measurable_id.const_mul 3) measurable_const
  refine ⟨?_, upper⟩
  apply ((lower.indicator passes).add (terminal.indicator passes.compl)).congr
  exact Filter.Eventually.of_forall fun label => by
    by_cases pass : 3 * label < capacity <;> simp [Set.indicator, pass]

#print axioms normalizedRosserMeanGap_response_integrable

end

end UnifiedSievePilot
