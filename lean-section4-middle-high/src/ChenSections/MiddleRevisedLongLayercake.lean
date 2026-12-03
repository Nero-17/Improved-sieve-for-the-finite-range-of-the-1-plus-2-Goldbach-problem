import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.Compact

namespace ChenSections.MiddleRevised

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
theorem integral_sub_le_of_closed_superlevel_discrepancy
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

private theorem eq_Icc_of_nonempty_isCompact_ordConnected {spatialLevel : Set ℝ}
    (nonempty : spatialLevel.Nonempty) (compact : IsCompact spatialLevel)
    (ordConnected : OrdConnected spatialLevel) :
    spatialLevel = Icc (sInf spatialLevel) (sSup spatialLevel) := by
  ext x
  constructor
  · intro member
    exact ⟨csInf_le compact.bddBelow member, le_csSup compact.bddAbove member⟩
  · intro member
    exact ordConnected.out (compact.sInf_mem nonempty) (compact.sSup_mem nonempty) member

/-- A continuous weight on a compact prime range can be tested against closed
intervals when its positive levels there are order-connected. The tests include
singleton intervals, which may have positive mass under the prime measure. -/
theorem integral_Icc_sub_le_of_closed_interval_discrepancy
    {μ ν : Measure ℝ} {weight : ℝ → ℝ} {lower upper maximumHeight intervalError : ℝ}
    (finiteμ : μ (Icc lower upper) ≠ ⊤) (finiteν : ν (Icc lower upper) ≠ ⊤)
    (continuousWeight : Continuous weight)
    (maximumHeight_nonneg : 0 ≤ maximumHeight) (intervalError_nonneg : 0 ≤ intervalError)
    (nonnegative : ∀ x ∈ Icc lower upper, 0 ≤ weight x)
    (bounded : ∀ x ∈ Icc lower upper, weight x ≤ maximumHeight)
    (levelOrderConnected : ∀ height ∈ Ioc 0 maximumHeight,
      OrdConnected ({x | height ≤ weight x} ∩ Icc lower upper))
    (intervalDiscrepancy : ∀ {left right}, left ≤ right → Icc left right ⊆ Icc lower upper →
      μ.real (Icc left right) ≤ ν.real (Icc left right) + intervalError) :
    (∫ x in Icc lower upper, weight x ∂μ) - (∫ x in Icc lower upper, weight x ∂ν) ≤
      maximumHeight * intervalError := by
  let : IsFiniteMeasure (μ.restrict (Icc lower upper)) := isFiniteMeasure_restrict.mpr finiteμ
  let : IsFiniteMeasure (ν.restrict (Icc lower upper)) := isFiniteMeasure_restrict.mpr finiteν
  have bounds {measure : Measure ℝ} : ∀ᵐ x ∂measure.restrict (Icc lower upper),
      weight x ∈ Icc 0 maximumHeight := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x member => ⟨nonnegative x member, bounded x member⟩
  have integrableμ : IntegrableOn weight (Icc lower upper) μ :=
    Integrable.of_mem_Icc 0 maximumHeight continuousWeight.measurable.aemeasurable bounds
  have integrableν : IntegrableOn weight (Icc lower upper) ν :=
    Integrable.of_mem_Icc 0 maximumHeight continuousWeight.measurable.aemeasurable bounds
  apply integral_sub_le_of_closed_superlevel_discrepancy maximumHeight_nonneg integrableμ
    integrableν (bounds.mono fun _ member => member.1) (bounds.mono fun _ member => member.1)
    (bounds.mono fun _ member => member.2) (bounds.mono fun _ member => member.2)
  intro height height_mem
  have closedLevel : IsClosed {x : ℝ | height ≤ weight x} :=
    isClosed_le continuous_const continuousWeight
  rw [measureReal_restrict_apply closedLevel.measurableSet,
    measureReal_restrict_apply closedLevel.measurableSet]
  let spatialLevel : Set ℝ := {x | height ≤ weight x} ∩ Icc lower upper
  change μ.real spatialLevel ≤ ν.real spatialLevel + intervalError
  by_cases nonempty : spatialLevel.Nonempty
  · have compact : IsCompact spatialLevel := isCompact_Icc.inter_left closedLevel
    have interval := eq_Icc_of_nonempty_isCompact_ordConnected nonempty compact
      (levelOrderConnected height height_mem)
    rw [interval]
    exact intervalDiscrepancy (le_csSup compact.bddAbove (compact.sInf_mem nonempty))
      (by rw [← interval]; exact inter_subset_right)
  · rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
    simpa using intervalError_nonneg

/-- A sharp lower gate uses a half-open test at the gate and closed tests
for interior levels. In both cases the upper endpoint contributes its mass. -/
theorem integral_Ioc_sub_le_of_interval_discrepancy
    {μ ν : Measure ℝ} {weight : ℝ → ℝ} {lower upper maximumHeight intervalError : ℝ}
    (finiteμ : μ (Ioc lower upper) ≠ ⊤) (finiteν : ν (Ioc lower upper) ≠ ⊤)
    (continuousWeight : Continuous weight)
    (maximumHeight_nonneg : 0 ≤ maximumHeight) (intervalError_nonneg : 0 ≤ intervalError)
    (nonnegative : ∀ x ∈ Icc lower upper, 0 ≤ weight x)
    (bounded : ∀ x ∈ Icc lower upper, weight x ≤ maximumHeight)
    (levelOrderConnected : ∀ height ∈ Ioc 0 maximumHeight,
      OrdConnected ({x | height ≤ weight x} ∩ Icc lower upper))
    (closedIntervalDiscrepancy : ∀ {left right}, lower < left → left ≤ right → right ≤ upper →
      μ.real (Icc left right) ≤ ν.real (Icc left right) + intervalError)
    (halfOpenIntervalDiscrepancy : ∀ {right}, lower ≤ right → right ≤ upper →
      μ.real (Ioc lower right) ≤ ν.real (Ioc lower right) + intervalError) :
    (∫ x in Ioc lower upper, weight x ∂μ) - (∫ x in Ioc lower upper, weight x ∂ν) ≤
      maximumHeight * intervalError := by
  have intersection : Icc lower upper ∩ Ioc lower upper = Ioc lower upper :=
    inter_eq_right.mpr Ioc_subset_Icc_self
  have restrictedDiscrepancy : ∀ {left right}, left ≤ right →
      Icc left right ⊆ Icc lower upper →
      (μ.restrict (Ioc lower upper)).real (Icc left right) ≤
        (ν.restrict (Ioc lower upper)).real (Icc left right) + intervalError := by
    intro left right ordered contained
    have leftAbove : lower ≤ left := (contained ⟨le_rfl, ordered⟩).1
    have rightBelow : right ≤ upper := (contained ⟨ordered, le_rfl⟩).2
    rw [measureReal_restrict_apply measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc]
    rcases leftAbove.eq_or_lt with equal | strict
    · subst left
      have gateIntersection : Icc lower right ∩ Ioc lower upper = Ioc lower right := by
        ext x
        constructor
        · exact fun member => ⟨member.2.1, member.1.2⟩
        · exact fun member => ⟨⟨member.1.le, member.2⟩, ⟨member.1, member.2.trans rightBelow⟩⟩
      rw [gateIntersection]
      exact halfOpenIntervalDiscrepancy ordered rightBelow
    · have containedInGate : Icc left right ⊆ Ioc lower upper := fun _ member =>
        ⟨strict.trans_le member.1, member.2.trans rightBelow⟩
      rw [inter_eq_left.mpr containedInGate]
      exact closedIntervalDiscrepancy strict ordered rightBelow
  have comparison := integral_Icc_sub_le_of_closed_interval_discrepancy
    (μ := μ.restrict (Ioc lower upper)) (ν := ν.restrict (Ioc lower upper))
    (lower := lower) (upper := upper)
    (by simpa only [Measure.restrict_apply measurableSet_Icc, intersection] using finiteμ)
    (by simpa only [Measure.restrict_apply measurableSet_Icc, intersection] using finiteν)
    continuousWeight maximumHeight_nonneg intervalError_nonneg nonnegative bounded
    levelOrderConnected restrictedDiscrepancy
  simpa only [Measure.restrict_restrict measurableSet_Icc, intersection] using comparison

#print axioms integral_sub_le_of_closed_superlevel_discrepancy
#print axioms integral_Icc_sub_le_of_closed_interval_discrepancy
#print axioms integral_Ioc_sub_le_of_interval_discrepancy

end ChenSections.MiddleRevised
