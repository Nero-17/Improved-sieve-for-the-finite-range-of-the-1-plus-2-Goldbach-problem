import SprintRosserFullModel
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def rosserRealMass (startsTested : Bool) (capacity top : ℝ) : ℝ :=
  (continuousFirstRejectionMass startsTested capacity 1 top).toReal

def rosserRealResponse (startsTested : Bool) (capacity label : ℝ) : ℝ :=
  if startsTested then
    if capacity ≤ 3 * label then 1 / label ^ 2
    else rosserRealMass false (capacity - label) label / label
  else rosserRealMass true (capacity - label) label / label

theorem measurable_rosserRealMass (startsTested : Bool) :
    Measurable (fun p : ℝ × ℝ => rosserRealMass startsTested p.1 p.2) := by
  change Measurable (ENNReal.toReal ∘
    (fun p : ℝ × ℝ => continuousFirstRejectionMass startsTested p.1 1 p.2))
  exact ENNReal.measurable_toReal.comp (measurable_continuousFirstRejectionMass startsTested)

theorem rosserRealMass_nonneg (startsTested : Bool) (capacity top : ℝ) :
    0 ≤ rosserRealMass startsTested capacity top := ENNReal.toReal_nonneg

theorem rosserRealMass_le_top (startsTested : Bool) (capacity : ℝ) {top : ℝ} (topLe : 1 ≤ top) :
    rosserRealMass startsTested capacity top ≤ top := by
  calc
    _ ≤ (ENNReal.ofReal top).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (continuousFirstRejectionMass_le_top startsTested capacity topLe)
    _ = _ := ENNReal.toReal_ofReal (zero_le_one.trans topLe)

theorem measurable_rosserRealContinuation (phase : Bool) (capacity : ℝ) :
    Measurable (fun label : ℝ => rosserRealMass phase (capacity - label) label / label) := by
  have parameter : Measurable (fun label : ℝ => (capacity - label, label)) := by fun_prop
  have response : Measurable (fun label : ℝ => rosserRealMass phase (capacity - label) label) := by
    change Measurable ((fun p : ℝ × ℝ => rosserRealMass phase p.1 p.2) ∘
      (fun label : ℝ => (capacity - label, label)))
    exact (measurable_rosserRealMass phase).comp parameter
  change Measurable ((fun p : ℝ × ℝ => p.1 / p.2) ∘
    (fun label : ℝ => (rosserRealMass phase (capacity - label) label, label)))
  exact measurable_div.comp (response.prodMk measurable_id)

theorem measurable_rosserRealResponse (startsTested : Bool) (capacity : ℝ) :
    Measurable (rosserRealResponse startsTested capacity) := by
  change Measurable (fun label : ℝ => if startsTested = true then
    if capacity ≤ 3 * label then 1 / label ^ 2
    else rosserRealMass false (capacity - label) label / label
    else rosserRealMass true (capacity - label) label / label)
  by_cases tested : startsTested = true
  · simp only [tested, ite_true]
    have stops : MeasurableSet {label : ℝ | capacity ≤ 3 * label} :=
      measurableSet_le measurable_const (measurable_id.const_mul 3)
    have terminal : Measurable (fun label : ℝ => 1 / label ^ 2) := by fun_prop
    exact Measurable.ite stops terminal (measurable_rosserRealContinuation false capacity)
  · simp only [tested, ite_false]
    exact measurable_rosserRealContinuation true capacity

theorem rosserRealContinuation_bounds (phase : Bool) (capacity : ℝ) {label : ℝ} (labelLe : 1 ≤ label) :
    0 ≤ rosserRealMass phase (capacity - label) label / label ∧
      rosserRealMass phase (capacity - label) label / label ≤ 1 := by
  have positive : 0 < label := zero_lt_one.trans_le labelLe
  exact ⟨div_nonneg (rosserRealMass_nonneg _ _ _) positive.le,
    (div_le_one positive).mpr (rosserRealMass_le_top _ _ labelLe)⟩

theorem rosserRealResponse_bounds (startsTested : Bool) (capacity : ℝ) {label : ℝ} (labelLe : 1 ≤ label) :
    0 ≤ rosserRealResponse startsTested capacity label ∧ rosserRealResponse startsTested capacity label ≤ 1 := by
  cases startsTested
  · exact rosserRealContinuation_bounds true capacity labelLe
  · by_cases stops : capacity ≤ 3 * label
    · have labelPositive : 0 < label := zero_lt_one.trans_le labelLe
      have squareLarge : (1 : ℝ) ≤ label ^ 2 := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) labelLe 2
      simpa [rosserRealResponse, stops] using
        (And.intro (div_nonneg zero_le_one (sq_nonneg label))
          ((div_le_one (pow_pos labelPositive 2)).mpr squareLarge))
    · simpa only [rosserRealResponse, ite_true, stops, ite_false] using
        rosserRealContinuation_bounds false capacity labelLe

private theorem integrableOn_of_measurable_bounds {f : ℝ → ℝ} (measurable : Measurable f)
    {left right : ℝ} (bounds : ∀ label ∈ Icc left right, 0 ≤ f label ∧ f label ≤ 1) :
    IntegrableOn f (Icc left right) := by
  let μ : Measure ℝ := volume.restrict (Icc left right)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply_univ, Real.volume_Icc]⟩
  refine (integrable_const (1 : ℝ) (μ := μ)).mono' measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with label membership
  rw [Real.norm_eq_abs, abs_of_nonneg (bounds label membership).1]
  exact (bounds label membership).2

theorem integrableOn_rosserRealResponse (phase : Bool) (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) : IntegrableOn (rosserRealResponse phase capacity) (Icc left right) :=
  integrableOn_of_measurable_bounds (measurable_rosserRealResponse phase capacity)
    (fun label membership => rosserRealResponse_bounds phase capacity (leftLe.trans membership.1))

theorem integrableOn_rosserRealContinuation (phase : Bool) (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) :
    IntegrableOn (fun label => rosserRealMass phase (capacity - label) label / label) (Icc left right) :=
  integrableOn_of_measurable_bounds (measurable_rosserRealContinuation phase capacity)
    (fun label membership => rosserRealContinuation_bounds phase capacity (leftLe.trans membership.1))

/-- The ordinary real-valued integration rule, obtained from the concrete
nonnegative measure rather than assumed as part of the numerical model. -/
theorem rosserRealMass_response_integral (startsTested : Bool) (capacity top : ℝ) :
    rosserRealMass startsTested capacity top =
      ∫ label in Icc (1 : ℝ) top, rosserRealResponse startsTested capacity label := by
  have nonnegative : ∀ᵐ label ∂(volume.restrict (Icc (1 : ℝ) top)),
      0 ≤ rosserRealResponse startsTested capacity label := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with label membership
    exact (rosserRealResponse_bounds startsTested capacity membership.1).1
  unfold rosserRealMass
  rw [continuousFirstRejectionMass_recurrence]
  have same : (∫⁻ label in Icc (1 : ℝ) top,
      if startsTested then
        if capacity ≤ 3 * label then ENNReal.ofReal (1 / label ^ 2)
        else ENNReal.ofReal (1 / label) * continuousFirstRejectionMass false (capacity - label) 1 label
      else ENNReal.ofReal (1 / label) * continuousFirstRejectionMass true (capacity - label) 1 label) =
      ∫⁻ label in Icc (1 : ℝ) top, ENNReal.ofReal (rosserRealResponse startsTested capacity label) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with label membership
    have factorNonnegative : 0 ≤ 1 / label := div_nonneg zero_le_one (zero_le_one.trans membership.1)
    have cont (phase : Bool) : ENNReal.ofReal (1 / label) *
        continuousFirstRejectionMass phase (capacity - label) 1 label =
      ENNReal.ofReal (rosserRealMass phase (capacity - label) label / label) := by
      have product : ENNReal.ofReal ((1 / label) * rosserRealMass phase (capacity - label) label) =
          ENNReal.ofReal (1 / label) * continuousFirstRejectionMass phase (capacity - label) 1 label := by
        rw [ENNReal.ofReal_mul factorNonnegative, rosserRealMass,
          ENNReal.ofReal_toReal (continuousFirstRejectionMass_finite phase _ membership.1).ne]
      rw [← product]
      congr 1
      ring
    cases startsTested
    · exact cont true
    · by_cases stops : capacity ≤ 3 * label
      · simp [rosserRealResponse, stops]
      · simpa only [rosserRealResponse, ite_true, stops, ite_false] using cont false
  rw [same, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_rosserRealResponse startsTested capacity le_rfl) nonnegative,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae nonnegative)]

#print axioms rosserRealMass_response_integral
#print axioms integrableOn_rosserRealContinuation

end

end UnifiedSievePilot
