import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.Compact

namespace UnifiedSievePilot

open MeasureTheory Set

private theorem integrableOn_measureReal_closed_superlevel
    {α : Type*} [MeasurableSpace α] (measure : Measure α) [IsFiniteMeasure measure]
    (weight : α → ℝ) (maximumHeight : ℝ) :
    IntegrableOn (fun height => measure.real {x | height ≤ weight x}) (Ioc 0 maximumHeight) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 maximumHeight)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have antitone : Antitone (fun height => measure.real {x | height ≤ weight x}) := by
    intro lower upper ordered
    exact measureReal_mono (fun _ member => ordered.trans member)
  exact Integrable.of_mem_Icc 0 (measure.real univ) antitone.measurable.aemeasurable
    (Filter.Eventually.of_forall fun height =>
      ⟨measureReal_nonneg, measureReal_mono (subset_univ {x | height ≤ weight x})⟩)

/-- One-sided discrepancy of the closed positive levels gives the corresponding
weighted discrepancy. Both layer-cake integrals use the same height cutoff. -/
private theorem radial_integral_sub_le_of_closed_superlevel_discrepancy
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {weight : α → ℝ} {maximumHeight intervalError : ℝ}
    (maximumHeight_nonneg : 0 ≤ maximumHeight)
    (integrableμ : Integrable weight μ) (integrableν : Integrable weight ν)
    (nonnegμ : 0 ≤ᵐ[μ] weight) (nonnegν : 0 ≤ᵐ[ν] weight)
    (boundedμ : weight ≤ᵐ[μ] (fun _ => maximumHeight))
    (boundedν : weight ≤ᵐ[ν] (fun _ => maximumHeight))
    (levelDiscrepancy : ∀ height ∈ Ioc 0 maximumHeight,
      μ.real {x | height ≤ weight x} ≤ ν.real {x | height ≤ weight x} + intervalError) :
    (∫ x, weight x ∂μ) - (∫ x, weight x ∂ν) ≤ maximumHeight * intervalError := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 maximumHeight)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have intervalErrorIntegrable :
      IntegrableOn (fun _ : ℝ => intervalError) (Ioc 0 maximumHeight) :=
    integrable_const _
  have levelνIntegrable := integrableOn_measureReal_closed_superlevel ν weight maximumHeight
  have comparison := setIntegral_mono_on
    (integrableOn_measureReal_closed_superlevel μ weight maximumHeight)
    (levelνIntegrable.add intervalErrorIntegrable) measurableSet_Ioc levelDiscrepancy
  simp only [Pi.add_apply] at comparison
  rw [integral_add levelνIntegrable intervalErrorIntegrable, setIntegral_const,
    Real.volume_real_Ioc_of_le maximumHeight_nonneg, smul_eq_mul] at comparison
  rw [integrableμ.integral_eq_integral_Ioc_meas_le nonnegμ boundedμ,
    integrableν.integral_eq_integral_Ioc_meas_le nonnegν boundedν, sub_le_iff_le_add]
  simpa only [sub_zero, add_comm] using comparison

/-- Monotone radial tests can be bounded using closed prefix masses. Negative
refunds are put on the left as positive atoms before invoking this comparison. -/
theorem radial_integral_le_of_closed_prefix
    {μ ν : Measure ℝ} {kernel : ℝ → ℝ} {lower upper heightCap : ℝ}
    (finiteμ : μ (Icc lower upper) ≠ ⊤) (finiteν : ν (Icc lower upper) ≠ ⊤)
    (continuous : Continuous kernel) (heightCapNonneg : 0 ≤ heightCap)
    (decreasing : AntitoneOn kernel (Icc lower upper))
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ kernel u)
    (bounded : ∀ u ∈ Icc lower upper, kernel u ≤ heightCap)
    (prefixBound : ∀ t ∈ Icc lower upper, μ.real (Icc lower t) ≤ ν.real (Icc lower t)) :
    (∫ u in Icc lower upper, kernel u ∂μ) ≤ (∫ u in Icc lower upper, kernel u ∂ν) := by
  let μ' := μ.restrict (Icc lower upper)
  let ν' := ν.restrict (Icc lower upper)
  let : IsFiniteMeasure μ' := isFiniteMeasure_restrict.mpr finiteμ
  let : IsFiniteMeasure ν' := isFiniteMeasure_restrict.mpr finiteν
  have bounds {measure : Measure ℝ} :
      ∀ᵐ x ∂measure.restrict (Icc lower upper), kernel x ∈ Icc 0 heightCap := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x member => ⟨nonnegative x member, bounded x member⟩
  have integrableμ : Integrable kernel μ' :=
    Integrable.of_mem_Icc 0 heightCap continuous.measurable.aemeasurable bounds
  have integrableν : Integrable kernel ν' :=
    Integrable.of_mem_Icc 0 heightCap continuous.measurable.aemeasurable bounds
  have levelDiscrepancy (height : ℝ) (_ : height ∈ Ioc 0 heightCap) :
      μ'.real {x | height ≤ kernel x} ≤ ν'.real {x | height ≤ kernel x} + 0 := by
    let level := {x | height ≤ kernel x} ∩ Icc lower upper
    have closedLevel : IsClosed {x | height ≤ kernel x} :=
      isClosed_le continuous_const continuous
    have compactLevel : IsCompact level := isCompact_Icc.inter_left closedLevel
    have restricted (measure : Measure ℝ) :
        (measure.restrict (Icc lower upper)).real {x | height ≤ kernel x} = measure.real level := by
      unfold Measure.real
      rw [Measure.restrict_apply closedLevel.measurableSet]
    rw [show μ' = μ.restrict (Icc lower upper) from rfl, restricted,
      show ν' = ν.restrict (Icc lower upper) from rfl, restricted, add_zero]
    rcases level.eq_empty_or_nonempty with empty | nonempty
    · simp [empty]
    · have greatest : sSup level ∈ level := compactLevel.sSup_mem nonempty
      have upperIn : sSup level ∈ Icc lower upper := greatest.2
      have prefixEq : level = Icc lower (sSup level) := by
        ext u
        constructor
        · intro member
          exact ⟨member.2.1, le_csSup compactLevel.bddAbove member⟩
        · rintro ⟨lowerBound, upperBound⟩
          have inside : u ∈ Icc lower upper := ⟨lowerBound, upperBound.trans upperIn.2⟩
          exact ⟨greatest.1.trans (decreasing inside upperIn upperBound), inside⟩
      rw [prefixEq]
      exact prefixBound _ upperIn
  have weighted := radial_integral_sub_le_of_closed_superlevel_discrepancy (intervalError := 0)
    heightCapNonneg integrableμ integrableν (bounds.mono fun _ member => member.1)
    (bounds.mono fun _ member => member.1) (bounds.mono fun _ member => member.2)
    (bounds.mono fun _ member => member.2) levelDiscrepancy
  exact sub_nonpos.mp (by simpa only [mul_zero] using weighted)

#print axioms radial_integral_le_of_closed_prefix

end UnifiedSievePilot
