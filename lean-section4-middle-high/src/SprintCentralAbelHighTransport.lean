import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

namespace UnifiedSievePilot

open MeasureTheory Real Set

noncomputable section

/-- The high ordinary numerator has a flat part and then decreases linearly
to zero. Its quotient by the marked level is the actual Abel weight. -/
def centralHighAbelWeightAt (level mark : ℝ) : ℝ :=
  min 1 ((65 / 192 - mark) / (65 / 192 - 31 / 96)) / (level - mark)

theorem centralHighAbelWeightAt_measurable (level : ℝ) : Measurable (centralHighAbelWeightAt level) := by
  unfold centralHighAbelWeightAt
  fun_prop

theorem centralHighAbelWeightAt_mem_Icc {level : ℝ} (levelLower : 0.4838 ≤ level)
    {mark : ℝ} (member : mark ∈ Icc (21 / 80 : ℝ) (65 / 192)) :
    centralHighAbelWeightAt level mark ∈ Icc 0 ((level - 65 / 192)⁻¹) := by
  have positive : 0 < level - mark := by linarith only [member.2, levelLower]
  have numeratorNonneg : 0 ≤ min (1 : ℝ) ((65 / 192 - mark) / (65 / 192 - 31 / 96)) :=
    le_min zero_le_one (div_nonneg (sub_nonneg.mpr member.2) (by norm_num))
  refine ⟨div_nonneg numeratorNonneg positive.le, ?_⟩
  rw [centralHighAbelWeightAt, ← one_div]
  exact (div_le_div_of_nonneg_right (min_le_left _ _) positive.le).trans
    (div_le_div_of_nonneg_left zero_le_one (by linarith only [levelLower]) (by linarith only [member.2]))

theorem centralHighAbelWeightAt_on_flat {level mark : ℝ} (upper : mark ≤ 31 / 96) :
    centralHighAbelWeightAt level mark = 1 / (level - mark) := by
  unfold centralHighAbelWeightAt
  rw [min_eq_left]
  exact (le_div_iff₀ (by norm_num)).2 (by linarith only [upper])

theorem centralHighAbelWeightAt_on_ramp {level mark : ℝ} (lower : 31 / 96 ≤ mark) :
    centralHighAbelWeightAt level mark = ((65 / 192 - mark) / (65 / 192 - 31 / 96)) / (level - mark) := by
  unfold centralHighAbelWeightAt
  rw [min_eq_right]
  exact (div_le_iff₀ (by norm_num)).2 (by linarith only [lower])

/-- Positive superlevels of the high marked weight are intervals. The
lower endpoint is open only when clipped by the original lower fence. -/
theorem centralHighAbelWeightAt_superlevel {level height : ℝ} (levelLower : 0.4838 ≤ level)
    (heightBounds : height ∈ Ioc 0 ((level - 65 / 192 : ℝ)⁻¹)) :
    let superlevel := {mark | height ≤ centralHighAbelWeightAt level mark} ∩ Ioc (21 / 80 : ℝ) (65 / 192)
    superlevel = ∅ ∨
      ∃ left right, left ∈ Icc (21 / 80 : ℝ) (65 / 192) ∧
        right ∈ Icc left (65 / 192) ∧
        (superlevel = Ioc left right ∨ (21 / 80 < left ∧ superlevel = Icc left right)) := by
  let start := level - 1 / height
  let stop := ((65 / 192) - height * (level * (65 / 192 - 31 / 96))) /
    (1 - height * (65 / 192 - 31 / 96))
  let superlevel := {mark | height ≤ centralHighAbelWeightAt level mark} ∩ Ioc (21 / 80 : ℝ) (65 / 192)
  change superlevel = ∅ ∨ _
  have slopePositive : 0 < 1 - height * (65 / 192 - 31 / 96) := by
    have bound := mul_le_mul_of_nonneg_right heightBounds.2
      (by norm_num : (0 : ℝ) ≤ 65 / 192 - 31 / 96)
    have cap : (level - 65 / 192)⁻¹ ≤ ((0.4838 - 65 / 192 : ℝ)⁻¹) :=
      inv_anti₀ (by norm_num) (by linarith only [levelLower])
    have fixed := bound.trans (mul_le_mul_of_nonneg_right cap
      (by norm_num : (0 : ℝ) ≤ 65 / 192 - 31 / 96))
    norm_num at fixed
    linarith only [fixed]
  have membership {mark : ℝ} :
      mark ∈ superlevel ↔
        mark ∈ Ioc (21 / 80 : ℝ) (65 / 192) ∧ start ≤ mark ∧ mark ≤ stop := by
    have convertWeight (inside : mark ∈ Ioc (21 / 80 : ℝ) (65 / 192)) :
        height ≤ centralHighAbelWeightAt level mark ↔ start ≤ mark ∧ mark ≤ stop := by
      have denominator : 0 < level - mark := by linarith only [inside.2, levelLower]
      unfold centralHighAbelWeightAt
      rw [le_div_iff₀ denominator, le_min_iff, le_div_iff₀ (by norm_num : (0 : ℝ) < 65 / 192 - 31 / 96)]
      constructor
      · rintro ⟨first, second⟩
        constructor
        · have compared := (le_div_iff₀ heightBounds.1).2
            (show (level - mark) * height ≤ 1 by linarith only [first])
          dsimp [start]
          linarith only [compared]
        · apply (le_div_iff₀ slopePositive).2
          nlinarith only [second]
      · rintro ⟨first, second⟩
        have firstBound : level - mark ≤ 1 / height := by
          dsimp [start] at first
          linarith only [first]
        have lastBound := (le_div_iff₀ slopePositive).1 second
        constructor
        · simpa only [mul_comm height] using (le_div_iff₀ heightBounds.1).1 firstBound
        · nlinarith only [lastBound]
    exact ⟨fun member => ⟨member.2, (convertWeight member.2).1 member.1⟩,
      fun member => ⟨(convertWeight member.1).2 member.2, member.1⟩⟩
  rcases superlevel.eq_empty_or_nonempty with empty | ⟨witness, member⟩
  · exact Or.inl empty
  have inside := membership.mp member
  let upper := min (65 / 192 : ℝ) stop
  have witnessBelow : witness ≤ upper := le_min inside.1.2 inside.2.2
  have upperBelow : upper ≤ 65 / 192 := min_le_left _ _
  rcases le_or_gt start (21 / 80) with before | after
  · refine Or.inr ⟨21 / 80, upper, ⟨le_rfl, by norm_num⟩,
      ⟨inside.1.1.le.trans witnessBelow, upperBelow⟩, Or.inl ?_⟩
    ext mark
    rw [membership, mem_Ioc, mem_Ioc]
    change ((21 / 80 < mark ∧ mark ≤ 65 / 192) ∧ start ≤ mark ∧ mark ≤ stop) ↔
      21 / 80 < mark ∧ mark ≤ min (65 / 192) stop
    exact ⟨fun h => ⟨h.1.1, le_min h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1, h.2.trans (min_le_left _ _)⟩, before.trans h.1.le, h.2.trans (min_le_right _ _)⟩⟩
  · refine Or.inr ⟨start, upper, ⟨after.le, inside.2.1.trans inside.1.2⟩,
      ⟨inside.2.1.trans witnessBelow, upperBelow⟩, Or.inr ⟨after, ?_⟩⟩
    ext mark
    rw [membership, mem_Ioc, mem_Icc]
    change ((21 / 80 < mark ∧ mark ≤ 65 / 192) ∧ start ≤ mark ∧ mark ≤ stop) ↔
      start ≤ mark ∧ mark ≤ min (65 / 192) stop
    exact ⟨fun h => ⟨h.2.1, le_min h.1.2 h.2.2⟩,
      fun h => ⟨⟨after.trans_le h.1, h.2.trans (min_le_left _ _)⟩, h.1, h.2.trans (min_le_right _ _)⟩⟩

private theorem centralHighAbel_level_integrable {measure : Measure ℝ}
    [IsFiniteMeasure measure] (weight : ℝ → ℝ) (cap : ℝ) :
    IntegrableOn (fun height => measure.real {x | height ≤ weight x}) (Ioc 0 cap) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 cap)) := isFiniteMeasure_restrict.mpr (by simp)
  have decreasing : Antitone (fun height => measure.real {x | height ≤ weight x}) := by
    intro lower upper ordered
    exact measureReal_mono (fun _ member => ordered.trans member)
  exact Integrable.of_mem_Icc 0 (measure.real univ) decreasing.measurable.aemeasurable
    (Filter.Eventually.of_forall fun height =>
      ⟨measureReal_nonneg, measureReal_mono (subset_univ {x | height ≤ weight x})⟩)

private theorem centralHighAbel_integral_le_of_levels {μ ν : Measure ℝ} {fee level : ℝ}
    (levelLower : 0.4838 ≤ level)
    (finiteμ : μ (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤)
    (finiteν : ν (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤)
    (levels : ∀ height ∈ Ioc 0 ((level - 65 / 192 : ℝ)⁻¹),
      μ.real ({x | height ≤ centralHighAbelWeightAt level x} ∩ Ioc (21 / 80) (65 / 192)) ≤
        ν.real ({x | height ≤ centralHighAbelWeightAt level x} ∩ Ioc (21 / 80) (65 / 192)) + fee) :
    (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeightAt level x ∂μ) ≤
      (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeightAt level x ∂ν) +
        ((level - 65 / 192)⁻¹) * fee := by
  let μ' := μ.restrict (Ioc (21 / 80 : ℝ) (65 / 192))
  let ν' := ν.restrict (Ioc (21 / 80 : ℝ) (65 / 192))
  let cap : ℝ := (level - 65 / 192)⁻¹
  let : IsFiniteMeasure μ' := isFiniteMeasure_restrict.mpr finiteμ
  let : IsFiniteMeasure ν' := isFiniteMeasure_restrict.mpr finiteν
  have bounds {measure : Measure ℝ} :
      ∀ᵐ x ∂measure.restrict (Ioc (21 / 80 : ℝ) (65 / 192)), centralHighAbelWeightAt level x ∈ Icc 0 cap := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun _ member => centralHighAbelWeightAt_mem_Icc levelLower ⟨member.1.le, member.2⟩
  have integrableμ : Integrable (centralHighAbelWeightAt level) μ' :=
    Integrable.of_mem_Icc 0 cap (centralHighAbelWeightAt_measurable level).aemeasurable bounds
  have integrableν : Integrable (centralHighAbelWeightAt level) ν' :=
    Integrable.of_mem_Icc 0 cap (centralHighAbelWeightAt_measurable level).aemeasurable bounds
  have compare (height : ℝ) (inside : height ∈ Ioc 0 cap) :
      μ'.real {x | height ≤ centralHighAbelWeightAt level x} ≤
      ν'.real {x | height ≤ centralHighAbelWeightAt level x} + fee := by
    have measurable : MeasurableSet {x | height ≤ centralHighAbelWeightAt level x} :=
      measurableSet_le measurable_const (centralHighAbelWeightAt_measurable level)
    have restrict (measure : Measure ℝ) :
        (measure.restrict (Ioc (21 / 80 : ℝ) (65 / 192))).real {x | height ≤ centralHighAbelWeightAt level x} =
          measure.real ({x | height ≤ centralHighAbelWeightAt level x} ∩ Ioc (21 / 80) (65 / 192)) := by
      unfold Measure.real
      rw [Measure.restrict_apply measurable]
    rw [show μ' = μ.restrict (Ioc (21 / 80 : ℝ) (65 / 192)) from rfl, restrict,
      show ν' = ν.restrict (Ioc (21 / 80 : ℝ) (65 / 192)) from rfl, restrict]
    exact levels height inside
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 cap)) := isFiniteMeasure_restrict.mpr (by simp)
  have errorIntegrable : IntegrableOn (fun _ : ℝ => fee) (Ioc 0 cap) := integrable_const _
  have levelν := centralHighAbel_level_integrable (measure := ν') (centralHighAbelWeightAt level) cap
  have integralCompare := setIntegral_mono_on
    (centralHighAbel_level_integrable (measure := μ') (centralHighAbelWeightAt level) cap)
    (levelν.add errorIntegrable) measurableSet_Ioc compare
  simp only [Pi.add_apply] at integralCompare
  rw [integral_add levelν errorIntegrable, setIntegral_const,
    Real.volume_real_Ioc_of_le (show 0 ≤ cap by exact inv_nonneg.mpr (by linarith only [levelLower])), smul_eq_mul, sub_zero] at integralCompare
  rw [← integrableμ.integral_eq_integral_Ioc_meas_le
      (bounds.mono fun _ member => member.1) (bounds.mono fun _ member => member.2),
    ← integrableν.integral_eq_integral_Ioc_meas_le
      (bounds.mono fun _ member => member.1) (bounds.mono fun _ member => member.2)] at integralCompare
  exact integralCompare

/-- Upper physical comparison for the nonmonotone high ramp, paying one
uniform interval discrepancy multiplied by its cap. -/
theorem centralHighAbel_marked_integral_at_level_le {μ ν : Measure ℝ} {fee level : ℝ}
    (levelLower : 0.4838 ≤ level)
    (finiteμ : μ (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤)
    (finiteν : ν (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤) (nonnegative : 0 ≤ fee)
    (openInterval : ∀ {left right : ℝ}, left ∈ Icc (21 / 80) (65 / 192) → right ∈ Icc left (65 / 192) →
      μ.real (Ioc left right) ≤ ν.real (Ioc left right) + fee)
    (closedInterval : ∀ {left right : ℝ}, left ∈ Ioc (21 / 80) (65 / 192) → right ∈ Icc left (65 / 192) →
      μ.real (Icc left right) ≤ ν.real (Icc left right) + fee) :
    (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeightAt level x ∂μ) ≤
      (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeightAt level x ∂ν) +
        ((level - 65 / 192)⁻¹) * fee := by
  apply centralHighAbel_integral_le_of_levels levelLower finiteμ finiteν
  intro height inside
  rcases centralHighAbelWeightAt_superlevel levelLower inside with empty | ⟨left, right, leftIn, rightIn, openLevel | ⟨lower, closedLevel⟩⟩
  · rw [empty]
    simpa using nonnegative
  · rw [openLevel]
    exact openInterval leftIn rightIn
  · rw [closedLevel]
    exact closedInterval ⟨lower, leftIn.2⟩ rightIn

/-- The high ordinary numerator has a flat part and then decreases linearly
to zero. Its quotient by the marked level is the actual Abel weight. -/
def centralHighAbelWeight (mark : ℝ) : ℝ :=
  centralHighAbelWeightAt 0.4838 mark

theorem centralHighAbelWeight_measurable : Measurable centralHighAbelWeight :=
  centralHighAbelWeightAt_measurable 0.4838

theorem centralHighAbelWeight_mem_Icc
    {mark : ℝ} (member : mark ∈ Icc (21 / 80 : ℝ) (65 / 192)) :
    centralHighAbelWeight mark ∈ Icc 0 ((0.4838 - 65 / 192)⁻¹) :=
  centralHighAbelWeightAt_mem_Icc le_rfl member

theorem centralHighAbelWeight_on_flat {mark : ℝ} (upper : mark ≤ 31 / 96) :
    centralHighAbelWeight mark = 1 / (0.4838 - mark) :=
  centralHighAbelWeightAt_on_flat upper

theorem centralHighAbelWeight_on_ramp {mark : ℝ} (lower : 31 / 96 ≤ mark) :
    centralHighAbelWeight mark = ((65 / 192 - mark) / (65 / 192 - 31 / 96)) / (0.4838 - mark) :=
  centralHighAbelWeightAt_on_ramp lower

/-- Positive superlevels of the high marked weight are intervals. The
lower endpoint is open only when clipped by the original lower fence. -/
theorem centralHighAbelWeight_superlevel {height : ℝ}
    (heightBounds : height ∈ Ioc 0 ((0.4838 - 65 / 192 : ℝ)⁻¹)) :
    let level := {mark | height ≤ centralHighAbelWeight mark} ∩ Ioc (21 / 80 : ℝ) (65 / 192)
    level = ∅ ∨
      ∃ left right, left ∈ Icc (21 / 80 : ℝ) (65 / 192) ∧
        right ∈ Icc left (65 / 192) ∧
        (level = Ioc left right ∨ (21 / 80 < left ∧ level = Icc left right)) :=
  centralHighAbelWeightAt_superlevel le_rfl heightBounds

/-- Upper physical comparison for the nonmonotone high ramp, paying one
uniform interval discrepancy multiplied by its cap. -/
theorem centralHighAbel_marked_integral_le {μ ν : Measure ℝ} {fee : ℝ}
    (finiteμ : μ (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤)
    (finiteν : ν (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤) (nonnegative : 0 ≤ fee)
    (openInterval : ∀ {left right : ℝ}, left ∈ Icc (21 / 80) (65 / 192) → right ∈ Icc left (65 / 192) →
      μ.real (Ioc left right) ≤ ν.real (Ioc left right) + fee)
    (closedInterval : ∀ {left right : ℝ}, left ∈ Ioc (21 / 80) (65 / 192) → right ∈ Icc left (65 / 192) →
      μ.real (Icc left right) ≤ ν.real (Icc left right) + fee) :
    (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeight x ∂μ) ≤
      (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeight x ∂ν) +
        ((0.4838 - 65 / 192)⁻¹) * fee :=
  centralHighAbel_marked_integral_at_level_le le_rfl finiteμ finiteν nonnegative openInterval closedInterval

#print axioms centralHighAbel_marked_integral_le

end
end UnifiedSievePilot
