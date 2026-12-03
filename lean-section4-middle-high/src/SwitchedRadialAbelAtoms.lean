import SwitchedRadialAbel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace UnifiedSievePilot

open MeasureTheory Set Real
open scoped Classical ENNReal NNReal

noncomputable section

/-- The finite measure that assigns each indexed point its reciprocal weight. -/
def radialAtomicMeasure {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) : Measure ℝ :=
  ∑ i ∈ indices, (reciprocalWeight i : ℝ≥0∞) • Measure.dirac (point i)

private theorem radialAtomicMeasure_apply {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (range : Set ℝ) :
    radialAtomicMeasure indices point reciprocalWeight range =
      ∑ i ∈ indices.filter (fun i => point i ∈ range), (reciprocalWeight i : ℝ≥0∞) := by
  rw [radialAtomicMeasure, Measure.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases member : point i ∈ range <;> simp [member]

theorem radialAtomicMeasure_ne_top {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (range : Set ℝ) :
    radialAtomicMeasure indices point reciprocalWeight range ≠ ⊤ := by
  rw [radialAtomicMeasure_apply]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top

theorem radialAtomicMeasure_real {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (range : Set ℝ) :
    (radialAtomicMeasure indices point reciprocalWeight).real range =
      ∑ i ∈ indices.filter (fun i => point i ∈ range), (reciprocalWeight i : ℝ) := by
  change (radialAtomicMeasure indices point reciprocalWeight range).toReal = _
  rw [radialAtomicMeasure_apply, ENNReal.toReal_sum (fun _ _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal]

theorem integral_radialAtomicMeasure {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (weight : ℝ → ℝ) {range : Set ℝ} (measurable : MeasurableSet range) :
    (∫ u in range, weight u ∂radialAtomicMeasure indices point reciprocalWeight) =
      ∑ i ∈ indices.filter (fun i => point i ∈ range), ↑(reciprocalWeight i) * weight (point i) := by
  rw [← integral_indicator measurable, radialAtomicMeasure, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases member : point i ∈ range <;> simp [member]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

/-- The measure `du/u` on the positive logarithmic coordinate. -/
def radialReciprocalMeasure : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal u⁻¹

theorem integral_radialReciprocalMeasure (weight : ℝ → ℝ) {range : Set ℝ}
    (measurable : MeasurableSet range) (positive : range ⊆ Ioi (0 : ℝ)) :
    (∫ u in range, weight u ∂radialReciprocalMeasure) = ∫ u in range, weight u / u := by
  rw [radialReciprocalMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) weight measurable]
  apply setIntegral_congr_fun measurable
  intro u member
  change (ENNReal.ofReal u⁻¹).toReal • weight u = weight u / u
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (positive member).le), smul_eq_mul,
    div_eq_mul_inv, mul_comm]

theorem radialReciprocalMeasure_Icc_ne_top {left right : ℝ} (leftPositive : 0 < left) :
    radialReciprocalMeasure (Icc left right) ≠ ⊤ := by
  have continuousInverse : ContinuousOn (fun u : ℝ => u⁻¹) (Icc left right) :=
    continuousOn_id.inv₀ fun _ member => (leftPositive.trans_le member.1).ne'
  rw [radialReciprocalMeasure, withDensity_apply _ measurableSet_Icc]
  exact (continuousInverse.integrableOn_compact isCompact_Icc).lintegral_lt_top.ne

private theorem radial_integral_inv_Ioc {left right : ℝ} (leftPositive : 0 < left) (ordered : left ≤ right) :
    (∫ u in Ioc left right, u⁻¹) = Real.log right - Real.log left := by
  rw [← intervalIntegral.integral_of_le ordered]
  have avoidsZero : 0 ∉ uIcc left right := by
    rw [uIcc_of_le ordered]
    exact fun member => (not_lt_of_ge member.1) leftPositive
  rw [integral_inv avoidsZero, Real.log_div (leftPositive.trans_le ordered).ne' leftPositive.ne']

theorem radialReciprocalMeasure_real_Ioc {left right : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    radialReciprocalMeasure.real (Ioc left right) = Real.log right - Real.log left := by
  rw [← setIntegral_one_eq_measureReal, integral_radialReciprocalMeasure _ measurableSet_Ioc
    (fun _ member => leftPositive.trans member.1)]
  simpa only [one_div] using radial_integral_inv_Ioc leftPositive ordered

theorem radialReciprocalMeasure_real_Icc {left right : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    radialReciprocalMeasure.real (Icc left right) = Real.log right - Real.log left := by
  rw [← setIntegral_one_eq_measureReal, integral_radialReciprocalMeasure _ measurableSet_Icc
    (fun _ member => leftPositive.trans_le member.1), integral_Icc_eq_integral_Ioc]
  simpa only [one_div] using radial_integral_inv_Ioc leftPositive ordered

private theorem radial_setIntegral_add
    {μ ν : Measure ℝ} {kernel : ℝ → ℝ} {lower upper height : ℝ}
    (finiteμ : μ (Icc lower upper) ≠ ⊤) (finiteν : ν (Icc lower upper) ≠ ⊤)
    (continuous : Continuous kernel)
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ kernel u)
    (bounded : ∀ u ∈ Icc lower upper, kernel u ≤ height) :
    (∫ u in Icc lower upper, kernel u ∂(μ + ν)) =
      (∫ u in Icc lower upper, kernel u ∂μ) + (∫ u in Icc lower upper, kernel u ∂ν) := by
  rw [Measure.restrict_add]
  apply integral_add_measure
  · let : IsFiniteMeasure (μ.restrict (Icc lower upper)) := isFiniteMeasure_restrict.mpr finiteμ
    exact Integrable.of_mem_Icc 0 height continuous.measurable.aemeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun u inside => ⟨nonnegative u inside, bounded u inside⟩)
  · let : IsFiniteMeasure (ν.restrict (Icc lower upper)) := isFiniteMeasure_restrict.mpr finiteν
    exact Integrable.of_mem_Icc 0 height continuous.measurable.aemeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun u inside => ⟨nonnegative u inside, bounded u inside⟩)

private theorem radial_measureReal_add {μ ν : Measure ℝ} {range : Set ℝ}
    (measurable : MeasurableSet range) (finiteμ : μ range ≠ ⊤) (finiteν : ν range ≠ ⊤) :
    (μ + ν).real range = μ.real range + ν.real range := by
  rw [Measure.real, Measure.add_apply, ENNReal.toReal_add finiteμ finiteν]
  rfl

/-- A finite negative refund in a short-prime Abel envelope is justified
by placing the refund on the left as a positive atom. -/
theorem radial_signed_abel_of_prefix
    {α β : Type*} (indices : Finset α) (refunds : Finset β)
    (point : α → ℝ) (refundPoint : β → ℝ) (weight : α → ℝ≥0) (refundWeight : β → ℝ≥0)
    (initial : ℝ≥0) {kernel : ℝ → ℝ} {lower upper height : ℝ}
    (lowerPositive : 0 < lower) (ordered : lower ≤ upper)
    (continuous : Continuous kernel) (heightNonnegative : 0 ≤ height)
    (decreasing : AntitoneOn kernel (Icc lower upper))
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ kernel u)
    (bounded : ∀ u ∈ Icc lower upper, kernel u ≤ height)
    (prefixBound : ∀ t ∈ Icc lower upper,
      (∑ i ∈ indices.filter (fun i => point i ∈ Icc lower t), (weight i : ℝ)) +
        (∑ i ∈ refunds.filter (fun i => refundPoint i ∈ Icc lower t), (refundWeight i : ℝ)) ≤
          log t - log lower + initial) :
    (∑ i ∈ indices.filter (fun i => point i ∈ Icc lower upper), (weight i : ℝ) * kernel (point i)) ≤
      (∫ u in lower..upper, kernel u / u) + initial * kernel lower -
        (∑ i ∈ refunds.filter (fun i => refundPoint i ∈ Icc lower upper),
          (refundWeight i : ℝ) * kernel (refundPoint i)) := by
  let atom := radialAtomicMeasure indices point weight
  let refund := radialAtomicMeasure refunds refundPoint refundWeight
  let anchor := radialAtomicMeasure ({()} : Finset Unit) (fun _ => lower) (fun _ => initial)
  have atomFinite (range : Set ℝ) : atom range ≠ ⊤ := radialAtomicMeasure_ne_top _ _ _ _
  have refundFinite (range : Set ℝ) : refund range ≠ ⊤ := radialAtomicMeasure_ne_top _ _ _ _
  have anchorFinite (range : Set ℝ) : anchor range ≠ ⊤ := radialAtomicMeasure_ne_top _ _ _ _
  have kernels :=
    radial_integral_le_of_closed_prefix (μ := atom + refund) (ν := radialReciprocalMeasure + anchor)
      (lower := lower) (upper := upper) (heightCap := height)
      (by rw [Measure.add_apply]; exact ENNReal.add_ne_top.mpr ⟨atomFinite _, refundFinite _⟩)
      (by
        rw [Measure.add_apply]
        exact ENNReal.add_ne_top.mpr
          ⟨radialReciprocalMeasure_Icc_ne_top lowerPositive, anchorFinite _⟩)
      continuous heightNonnegative decreasing nonnegative bounded (fun t range => by
        rw [radial_measureReal_add measurableSet_Icc (atomFinite _) (refundFinite _),
          radial_measureReal_add measurableSet_Icc (radialReciprocalMeasure_Icc_ne_top lowerPositive)
            (anchorFinite _), radialReciprocalMeasure_real_Icc lowerPositive range.1]
        unfold atom refund anchor
        rw [radialAtomicMeasure_real, radialAtomicMeasure_real, radialAtomicMeasure_real]
        simp only [Finset.filter_singleton, mem_Icc, le_rfl, range.1, and_self, ite_true,
          Finset.sum_singleton]
        exact prefixBound t range)
  rw [radial_setIntegral_add (atomFinite _) (refundFinite _) continuous nonnegative bounded,
    radial_setIntegral_add (radialReciprocalMeasure_Icc_ne_top lowerPositive) (anchorFinite _)
      continuous nonnegative bounded] at kernels
  unfold atom refund anchor at kernels
  rw [integral_radialAtomicMeasure _ _ _ _ measurableSet_Icc,
    integral_radialAtomicMeasure _ _ _ _ measurableSet_Icc,
    integral_radialAtomicMeasure _ _ _ _ measurableSet_Icc,
    integral_radialReciprocalMeasure _ measurableSet_Icc (fun _ member => lowerPositive.trans_le member.1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered] at kernels
  simp only [Finset.filter_singleton, mem_Icc, le_rfl, ordered, and_self, ite_true, Finset.sum_singleton] at kernels
  simp only [mem_Icc]
  exact (le_sub_iff_add_le).mpr kernels

#print axioms radial_signed_abel_of_prefix

end
end UnifiedSievePilot

