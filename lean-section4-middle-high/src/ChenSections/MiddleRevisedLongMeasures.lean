import ChenSections.MiddleRevisedLongLayercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace ChenSections.MiddleRevised

open MeasureTheory Set
open scoped Classical ENNReal NNReal

noncomputable section

/-- The finite measure that assigns each indexed point its reciprocal weight. -/
def longColumnAtomicMeasure {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) : Measure ℝ :=
  ∑ i ∈ indices, (reciprocalWeight i : ℝ≥0∞) • Measure.dirac (point i)

private theorem longColumnAtomicMeasure_apply {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (range : Set ℝ) :
    longColumnAtomicMeasure indices point reciprocalWeight range =
      ∑ i ∈ indices.filter (fun i => point i ∈ range), (reciprocalWeight i : ℝ≥0∞) := by
  rw [longColumnAtomicMeasure, Measure.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases member : point i ∈ range <;> simp [member]

theorem longColumnAtomicMeasure_ne_top {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (range : Set ℝ) :
    longColumnAtomicMeasure indices point reciprocalWeight range ≠ ⊤ := by
  rw [longColumnAtomicMeasure_apply]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top

theorem longColumnAtomicMeasure_real {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (range : Set ℝ) :
    (longColumnAtomicMeasure indices point reciprocalWeight).real range =
      ∑ i ∈ indices.filter (fun i => point i ∈ range), (reciprocalWeight i : ℝ) := by
  change (longColumnAtomicMeasure indices point reciprocalWeight range).toReal = _
  rw [longColumnAtomicMeasure_apply, ENNReal.toReal_sum (fun _ _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal]

theorem integral_longColumnAtomicMeasure {ι : Type*} (indices : Finset ι) (point : ι → ℝ)
    (reciprocalWeight : ι → ℝ≥0) (weight : ℝ → ℝ) {range : Set ℝ} (measurable : MeasurableSet range) :
    (∫ u in range, weight u ∂longColumnAtomicMeasure indices point reciprocalWeight) =
      ∑ i ∈ indices.filter (fun i => point i ∈ range), ↑(reciprocalWeight i) * weight (point i) := by
  rw [← integral_indicator measurable, longColumnAtomicMeasure, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases member : point i ∈ range <;> simp [member]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

/-- The measure `du/u` on the positive logarithmic coordinate. -/
def longColumnReciprocalMeasure : Measure ℝ :=
  volume.withDensity fun u => ENNReal.ofReal u⁻¹

theorem integral_longColumnReciprocalMeasure (weight : ℝ → ℝ) {range : Set ℝ}
    (measurable : MeasurableSet range) (positive : range ⊆ Ioi (0 : ℝ)) :
    (∫ u in range, weight u ∂longColumnReciprocalMeasure) = ∫ u in range, weight u / u := by
  rw [longColumnReciprocalMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) weight measurable]
  apply setIntegral_congr_fun measurable
  intro u member
  change (ENNReal.ofReal u⁻¹).toReal • weight u = weight u / u
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (positive member).le), smul_eq_mul,
    div_eq_mul_inv, mul_comm]

theorem longColumnReciprocalMeasure_Icc_ne_top {left right : ℝ} (leftPositive : 0 < left) :
    longColumnReciprocalMeasure (Icc left right) ≠ ⊤ := by
  have continuousInverse : ContinuousOn (fun u : ℝ => u⁻¹) (Icc left right) :=
    continuousOn_id.inv₀ fun _ member => (leftPositive.trans_le member.1).ne'
  rw [longColumnReciprocalMeasure, withDensity_apply _ measurableSet_Icc]
  exact (continuousInverse.integrableOn_compact isCompact_Icc).lintegral_lt_top.ne

private theorem integral_inv_Ioc {left right : ℝ} (leftPositive : 0 < left) (ordered : left ≤ right) :
    (∫ u in Ioc left right, u⁻¹) = Real.log right - Real.log left := by
  rw [← intervalIntegral.integral_of_le ordered]
  have avoidsZero : 0 ∉ uIcc left right := by
    rw [uIcc_of_le ordered]
    exact fun member => (not_lt_of_ge member.1) leftPositive
  rw [integral_inv avoidsZero, Real.log_div (leftPositive.trans_le ordered).ne' leftPositive.ne']

theorem longColumnReciprocalMeasure_real_Ioc {left right : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    longColumnReciprocalMeasure.real (Ioc left right) = Real.log right - Real.log left := by
  rw [← setIntegral_one_eq_measureReal, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
    (fun _ member => leftPositive.trans member.1)]
  simpa only [one_div] using integral_inv_Ioc leftPositive ordered

theorem longColumnReciprocalMeasure_real_Icc {left right : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    longColumnReciprocalMeasure.real (Icc left right) = Real.log right - Real.log left := by
  rw [← setIntegral_one_eq_measureReal, integral_longColumnReciprocalMeasure _ measurableSet_Icc
    (fun _ member => leftPositive.trans_le member.1), integral_Icc_eq_integral_Ioc]
  simpa only [one_div] using integral_inv_Ioc leftPositive ordered

#print axioms integral_longColumnAtomicMeasure
#print axioms integral_longColumnReciprocalMeasure
#print axioms longColumnReciprocalMeasure_real_Ioc
#print axioms longColumnReciprocalMeasure_real_Icc

end

end ChenSections.MiddleRevised
