import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnifiedSievePilot

open MeasureTheory Set

private theorem centralAbel_superlevel_integrable {measure : Measure ℝ}
    [IsFiniteMeasure measure] (weight : ℝ → ℝ) (heightCap : ℝ) :
    IntegrableOn (fun height => measure.real {x | height ≤ weight x}) (Ioc 0 heightCap) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 heightCap)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have decreasing : Antitone (fun height => measure.real {x | height ≤ weight x}) := by
    intro lower upper ordered
    exact measureReal_mono (fun _ member => ordered.trans member)
  exact Integrable.of_mem_Icc 0 (measure.real univ) decreasing.measurable.aemeasurable
    (Filter.Eventually.of_forall fun height =>
      ⟨measureReal_nonneg, measureReal_mono (subset_univ {x | height ≤ weight x})⟩)

private theorem centralAbel_superlevel_interval {weight : ℝ → ℝ} {left right height : ℝ}
    (increasing : MonotoneOn weight (Icc left right))
    (nonempty : ({x | height ≤ weight x} ∩ Ioc left right).Nonempty) :
    ∃ start ∈ Icc left right,
      ({x | height ≤ weight x} ∩ Ioc left right) = Ioc start right ∨
        (({x | height ≤ weight x} ∩ Ioc left right) = Icc start right ∧ left < start) := by
  let levels := {x | height ≤ weight x} ∩ Ioc left right
  have bounded : BddBelow levels := ⟨left, fun _ member => member.2.1.le⟩
  have startLower : left ≤ sInf levels := le_csInf nonempty (fun _ member => member.2.1.le)
  obtain ⟨witness, membership⟩ := nonempty
  have startUpper : sInf levels ≤ right := (csInf_le bounded membership).trans membership.2.2
  refine ⟨sInf levels, ⟨startLower, startUpper⟩, ?_⟩
  have aboveStart {x : ℝ} (later : sInf levels < x) (upper : x ≤ right) : x ∈ levels := by
    have existsEarlier : ∃ earlier ∈ levels, earlier < x := by
      by_contra! absent
      exact later.not_ge (le_csInf ⟨witness, membership⟩ absent)
    obtain ⟨earlier, earlierMem, earlierLt⟩ := existsEarlier
    have inside : x ∈ Ioc left right := ⟨startLower.trans_lt later, upper⟩
    exact ⟨earlierMem.1.trans (increasing ⟨earlierMem.2.1.le, earlierMem.2.2⟩
      ⟨inside.1.le, inside.2⟩ earlierLt.le), inside⟩
  by_cases startsClosed : sInf levels ∈ levels
  · right
    refine ⟨?_, startsClosed.2.1⟩
    apply Set.Subset.antisymm
    · exact fun x member => ⟨csInf_le bounded member, member.2.2⟩
    · intro x member
      rcases member.1.eq_or_lt with equal | later
      · exact equal ▸ startsClosed
      · exact aboveStart later member.2
  · left
    apply Set.Subset.antisymm
    · intro x member
      refine ⟨lt_of_le_of_ne (csInf_le bounded member) ?_, member.2.2⟩
      intro equal
      exact startsClosed (equal.symm ▸ member)
    · exact fun x member => aboveStart member.1 member.2

/-- One-sided Abel comparison for the actual outer mark measure. The
constant part uses the full-window discrepancy, while the increase of the
kernel uses the largest suffix discrepancy. Both suffix endpoint conventions
are included, so prime atoms at a threshold are covered. -/
theorem centralAbel_marked_integral_le {μ ν : Measure ℝ} {weight : ℝ → ℝ}
    {left right totalError suffixError : ℝ} (ordered : left ≤ right)
    (finiteμ : μ (Ioc left right) ≠ ⊤) (finiteν : ν (Ioc left right) ≠ ⊤)
    (measurable : Measurable weight) (increasing : MonotoneOn weight (Icc left right))
    (nonnegative : 0 ≤ weight left) (suffixNonnegative : 0 ≤ suffixError)
    (total : μ.real (Ioc left right) - ν.real (Ioc left right) ≤ totalError)
    (openSuffix : ∀ start ∈ Icc left right,
      μ.real (Ioc start right) ≤ ν.real (Ioc start right) + suffixError)
    (closedSuffix : ∀ start ∈ Ioc left right,
      μ.real (Icc start right) ≤ ν.real (Icc start right) + suffixError) :
    (∫ x in Ioc left right, weight x ∂μ) - (∫ x in Ioc left right, weight x ∂ν) ≤
      weight left * totalError + (weight right - weight left) * suffixError := by
  let μ' := μ.restrict (Ioc left right)
  let ν' := ν.restrict (Ioc left right)
  let : IsFiniteMeasure μ' := isFiniteMeasure_restrict.mpr finiteμ
  let : IsFiniteMeasure ν' := isFiniteMeasure_restrict.mpr finiteν
  let increment (x : ℝ) := weight x - weight left
  let heightCap := weight right - weight left
  have heightNonnegative : 0 ≤ heightCap :=
    sub_nonneg.mpr (increasing ⟨le_rfl, ordered⟩ ⟨ordered, le_rfl⟩ ordered)
  have incrementMeasurable : Measurable increment := measurable.sub measurable_const
  have incrementIncreasing : MonotoneOn increment (Icc left right) := by
    intro first firstMem second secondMem comparison
    exact sub_le_sub_right (increasing firstMem secondMem comparison) _
  have bounds {measure : Measure ℝ} :
      ∀ᵐ x ∂measure.restrict (Ioc left right), increment x ∈ Icc 0 heightCap := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x member => ?_
    have inside : x ∈ Icc left right := ⟨member.1.le, member.2⟩
    exact ⟨sub_nonneg.mpr (increasing ⟨le_rfl, ordered⟩ inside member.1.le),
      sub_le_sub_right (increasing inside ⟨ordered, le_rfl⟩ member.2) _⟩
  have integrableμ : Integrable increment μ' :=
    Integrable.of_mem_Icc 0 heightCap incrementMeasurable.aemeasurable bounds
  have integrableν : Integrable increment ν' :=
    Integrable.of_mem_Icc 0 heightCap incrementMeasurable.aemeasurable bounds
  have levels (height : ℝ) (_ : height ∈ Ioc 0 heightCap) :
      μ'.real {x | height ≤ increment x} ≤ ν'.real {x | height ≤ increment x} + suffixError := by
    let level := {x | height ≤ increment x} ∩ Ioc left right
    have restrictMeasurable : MeasurableSet {x | height ≤ increment x} :=
      measurableSet_le measurable_const incrementMeasurable
    have restrictReal (measure : Measure ℝ) :
        (measure.restrict (Ioc left right)).real {x | height ≤ increment x} =
          measure.real level := by
      unfold Measure.real
      rw [Measure.restrict_apply restrictMeasurable]
    rw [show μ' = μ.restrict (Ioc left right) from rfl, restrictReal,
      show ν' = ν.restrict (Ioc left right) from rfl, restrictReal]
    rcases level.eq_empty_or_nonempty with empty | nonempty
    · simpa [empty] using suffixNonnegative
    · obtain ⟨start, inside, openLevel | ⟨closedLevel, afterLeft⟩⟩ :=
        centralAbel_superlevel_interval incrementIncreasing nonempty
      · rw [show level = Ioc start right from openLevel]
        exact openSuffix start inside
      · rw [show level = Icc start right from closedLevel]
        exact closedSuffix start ⟨afterLeft, inside.2⟩
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 heightCap)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have errorIntegrable : IntegrableOn (fun _ : ℝ => suffixError) (Ioc 0 heightCap) :=
    integrable_const _
  have levelν := centralAbel_superlevel_integrable (measure := ν') increment heightCap
  have comparison := setIntegral_mono_on
    (centralAbel_superlevel_integrable (measure := μ') increment heightCap)
    (levelν.add errorIntegrable) measurableSet_Ioc levels
  simp only [Pi.add_apply] at comparison
  rw [integral_add levelν errorIntegrable, setIntegral_const,
    Real.volume_real_Ioc_of_le heightNonnegative, smul_eq_mul, sub_zero] at comparison
  rw [← integrableμ.integral_eq_integral_Ioc_meas_le
      (bounds.mono fun _ member => member.1) (bounds.mono fun _ member => member.2),
    ← integrableν.integral_eq_integral_Ioc_meas_le
      (bounds.mono fun _ member => member.1) (bounds.mono fun _ member => member.2)] at comparison
  have decompose : weight = fun x => weight left + increment x := by
    funext x
    dsimp [increment]
    ring
  have split {measure : Measure ℝ} [IsFiniteMeasure measure] (inc : Integrable increment measure) :
      (∫ x, weight x ∂measure) = measure.real univ * weight left + ∫ x, increment x ∂measure := by
    calc
      _ = ∫ x, weight left + increment x ∂measure :=
        congrArg (fun kernel : ℝ → ℝ => ∫ x, kernel x ∂measure) decompose
      _ = _ := by
        rw [integral_add (integrable_const (weight left)) inc, integral_const, smul_eq_mul]
  have massμ : μ'.real univ = μ.real (Ioc left right) := by
    simp [μ', Measure.real]
  have massν : ν'.real univ = ν.real (Ioc left right) := by
    simp [ν', Measure.real]
  change (∫ x, weight x ∂μ') - (∫ x, weight x ∂ν') ≤ _
  rw [split integrableμ, split integrableν, massμ, massν]
  have scaled := mul_le_mul_of_nonneg_left total nonnegative
  linarith only [comparison, scaled, show
    weight left * (μ.real (Ioc left right) - ν.real (Ioc left right)) =
      μ.real (Ioc left right) * weight left - ν.real (Ioc left right) * weight left by ring]

#print axioms centralAbel_marked_integral_le

end UnifiedSievePilot
