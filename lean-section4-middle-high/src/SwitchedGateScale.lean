import SwitchedLongTwoGateError
import Mathlib.MeasureTheory.Measure.WithDensity

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

private theorem pilotLongMap_window {scale : ℝ} (positive : 0 < scale) (left right : ℝ) :
    Measure.map (scale * ·) (volume.restrict (Ioc left right)) =
      ENNReal.ofReal scale⁻¹ • volume.restrict (Ioc (left * scale) (right * scale)) := by
  ext region measurable
  have scaleMeasurable : Measurable (scale * ·) := measurable_const_mul scale
  have endpointShift : (scale * ·) ⁻¹' Ioc (left * scale) (right * scale) = Ioc left right := by
    ext t
    change left * scale < scale * t ∧ scale * t ≤ right * scale ↔ left < t ∧ t ≤ right
    rw [mul_comm left scale, mul_comm right scale]
    constructor
    · rintro ⟨lower, upper⟩
      constructor
      · by_contra! opposite
        have product := mul_le_mul_of_nonneg_left opposite positive.le
        exact (not_lt_of_ge product) lower
      · by_contra! opposite
        have product := mul_lt_mul_of_pos_left opposite positive
        exact (not_lt_of_ge upper) product
    · rintro ⟨lower, upper⟩
      exact ⟨mul_lt_mul_of_pos_left lower positive, mul_le_mul_of_nonneg_left upper positive.le⟩
  rw [Measure.map_apply scaleMeasurable measurable,
    Measure.restrict_apply (scaleMeasurable measurable), smul_apply, smul_eq_mul,
    Measure.restrict_apply measurable, ← abs_of_pos (inv_pos.mpr positive),
    ← Real.volume_preimage_mul_left positive.ne' (region ∩ Ioc (left * scale) (right * scale)),
    preimage_inter, endpointShift]

private theorem pilotLongMap_pair {scale : ℝ} (positive : 0 < scale) (left right : ℝ) :
    Measure.map (Prod.map (scale * ·) (scale * ·)) (pilotLongGatePairMeasure left right left right) =
      ENNReal.ofReal (scale ^ 2)⁻¹ •
        pilotLongGatePairMeasure (left * scale) (right * scale) (left * scale) (right * scale) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc left right)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (left * scale) (right * scale))) :=
    isFiniteMeasure_restrict.mpr (by simp)
  unfold pilotLongGatePairMeasure
  rw [← Measure.map_prod_map _ _ (measurable_const_mul scale) (measurable_const_mul scale),
    pilotLongMap_window positive, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr positive.le)]
  congr 2
  rw [← mul_inv, pow_two]

/-- Multiplying both gate parameters scales the unnormalized Lebesgue integral by
the square of the scale, and preserves integrability in both directions. -/
theorem pilotLongPair_scale {scale : ℝ} (positive : 0 < scale) (left right : ℝ)
    (f : ℝ × ℝ → ℝ) :
    let relative := pilotLongGatePairMeasure left right left right
    let absolute := pilotLongGatePairMeasure (left * scale) (right * scale) (left * scale) (right * scale)
    (Integrable f absolute ↔ Integrable (fun z : ℝ × ℝ => f (z.1 * scale, z.2 * scale)) relative) ∧
      (∫ z, f z ∂absolute) = scale ^ 2 * ∫ z, f (z.1 * scale, z.2 * scale) ∂relative := by
  dsimp only
  let expand := (Homeomorph.mulLeft₀ scale positive.ne').toMeasurableEquiv
  let pair := expand.prodCongr expand
  let relative := pilotLongGatePairMeasure left right left right
  let absolute := pilotLongGatePairMeasure (left * scale) (right * scale) (left * scale) (right * scale)
  have pairApply (z : ℝ × ℝ) : pair z = (z.1 * scale, z.2 * scale) := by
    change (scale * z.1, scale * z.2) = _
    simp only [mul_comm]
  have pairMap : Measure.map pair relative = ENNReal.ofReal (scale ^ 2)⁻¹ • absolute :=
    pilotLongMap_pair positive left right
  have multiplierPositive : 0 < (scale ^ 2)⁻¹ := by positivity
  have integrable := pair.measurableEmbedding.integrable_map_iff (μ := relative) (g := f)
  rw [pairMap, integrable_smul_measure ((ENNReal.ofReal_pos.mpr multiplierPositive).ne')
    ENNReal.ofReal_ne_top] at integrable
  have integral := integral_map_equiv (μ := relative) pair f
  rw [pairMap, integral_smul_measure, ENNReal.toReal_ofReal multiplierPositive.le, smul_eq_mul] at integral
  change (Integrable f absolute ↔ Integrable (fun z => f (pair z)) relative) at integrable
  have scaleEquality :
      (scale ^ 2)⁻¹ * (∫ z, f z ∂absolute) =
        ∫ z, f (z.1 * scale, z.2 * scale) ∂relative := by
    simpa only [pairApply] using integral
  refine ⟨by simpa only [pairApply] using integrable, ?_⟩
  change (∫ z, f z ∂absolute) = _
  rw [← scaleEquality]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : scale ^ 2 ≠ 0), one_mul]

#print axioms pilotLongPair_scale

end

end UnifiedSievePilot
