import SprintRosserCellStep
import SprintRosserLargestAverage

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

/-- One actual independent prime may be added to the continuous majorant
without enlarging its charge. The continuous next-level values are evaluated
at the sampled label rather than at the smaller previous endpoint. -/
theorem normalizedRosserMeanGap_cell_domination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (density : ℕ → ℝ) (labels : Ω → ℕ → ℝ)
    (labelsMeasurable : ∀ p, Measurable (fun sample => labels sample p)) (largest : ℕ)
    (primes : List ℕ) (fresh : largest ∉ primes) (densitySmall : ∀ p ∈ largest :: primes, density p < 1)
    (densityPositive : 0 < density largest) {left : ℝ} (leftPositive : 0 < left)
    (upperMass lowerMass : ℝ → ℝ → ℝ) (capacity : ℝ) :
    let right := left / (1 - density largest)
    let draw := rosserCellLabel left (density largest)
    let gap := fun level => normalizedRosserMeanGap μ density labels level primes
    (∀ level, (gap level).1 ≤ left * upperMass level left ∧ (gap level).2 ≤ left * lowerMass level left) →
    (∀ label ∈ Icc left right, 0 ≤ upperMass (capacity - label) left ∧
      0 ≤ lowerMass (capacity - label) left ∧
      upperMass (capacity - label) left ≤ upperMass (capacity - label) label ∧
      lowerMass (capacity - label) left ≤ lowerMass (capacity - label) label) →
    IntegrableOn (fun label => if 3 * label < capacity then (gap (capacity - label)).2 / label ^ 2
      else 1 / label ^ 2) (Icc left right) →
    IntegrableOn (fun label => (gap (capacity - label)).1 / label ^ 2) (Icc left right) →
    IntegrableOn (fun label => if 3 * label < capacity then lowerMass (capacity - label) label / label
      else 1 / label ^ 2) (Icc left right) →
    IntegrableOn (fun label => upperMass (capacity - label) label / label) (Icc left right) →
    upperMass capacity right = upperMass capacity left + (∫ label in Icc left right,
      if 3 * label < capacity then lowerMass (capacity - label) label / label else 1 / label ^ 2) →
    lowerMass capacity right = lowerMass capacity left + (∫ label in Icc left right,
      upperMass (capacity - label) label / label) →
    let grown := normalizedRosserMeanGap (rosserUnitDraw.prod μ) density
      (rosserInsertDraw largest draw labels) capacity (largest :: primes)
    grown.1 ≤ right * upperMass capacity right ∧ grown.2 ≤ right * lowerMass capacity right := by
  intro right draw gap previous upward discreteUpper discreteLower continuousUpper continuousLower
    upperRecurrence lowerRecurrence grown
  have largestSmall := densitySmall largest (by simp)
  have rightPositive : 0 < right := div_pos leftPositive (sub_pos.mpr largestSmall)
  have measurableDraw : Measurable draw := by
    change Measurable (fun value : ℝ => left / (1 - density largest * value))
    fun_prop
  have split := normalizedRosserMeanGap_cons μ density labels labelsMeasurable draw measurableDraw
    capacity largest primes fresh densitySmall
  have upperExact : grown.1 / right = (gap capacity).1 / left + (∫ label in Icc left right,
      if 3 * label < capacity then (gap (capacity - label)).2 / label ^ 2 else 1 / label ^ 2) := by
    change (normalizedRosserMeanGap (rosserUnitDraw.prod μ) density
      (rosserInsertDraw largest draw labels) capacity (largest :: primes)).1 / right = _
    rw [split.1]
    have result := normalizedRosser_cell_step leftPositive densityPositive largestSmall (gap capacity).1
      (fun label => if 3 * label < capacity then (gap (capacity - label)).2 else 1)
    refine result.trans ?_
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro label _
    by_cases pass : 3 * label < capacity <;> simp [pass]
  have lowerExact : grown.2 / right = (gap capacity).2 / left + (∫ label in Icc left right,
      (gap (capacity - label)).1 / label ^ 2) := by
    change (normalizedRosserMeanGap (rosserUnitDraw.prod μ) density
      (rosserInsertDraw largest draw labels) capacity (largest :: primes)).2 / right = _
    rw [split.2]
    exact normalizedRosser_cell_step leftPositive densityPositive largestSmall (gap capacity).2
      (fun label => (gap (capacity - label)).1)
  have upperIntegral : (∫ label in Icc left right,
      if 3 * label < capacity then (gap (capacity - label)).2 / label ^ 2 else 1 / label ^ 2) ≤
      ∫ label in Icc left right,
        if 3 * label < capacity then lowerMass (capacity - label) label / label else 1 / label ^ 2 := by
    apply setIntegral_mono_on discreteUpper continuousUpper measurableSet_Icc
    intro label inside
    by_cases pass : 3 * label < capacity
    · simp only [pass, ite_true]
      exact rosser_cellContinuation_le leftPositive inside.1 (previous (capacity - label)).2
        (upward label inside).2.1 (upward label inside).2.2.2
    · simp [pass]
  have lowerIntegral : (∫ label in Icc left right, (gap (capacity - label)).1 / label ^ 2) ≤
      ∫ label in Icc left right, upperMass (capacity - label) label / label := by
    apply setIntegral_mono_on discreteLower continuousLower measurableSet_Icc
    intro label inside
    exact rosser_cellContinuation_le leftPositive inside.1 (previous (capacity - label)).1
      (upward label inside).1 (upward label inside).2.2.1
  constructor
  · rw [mul_comm right]
    apply (div_le_iff₀ rightPositive).mp
    rw [upperExact, upperRecurrence]
    apply add_le_add ((div_le_iff₀ leftPositive).mpr ?_) upperIntegral
    simpa only [mul_comm] using (previous capacity).1
  · rw [mul_comm right]
    apply (div_le_iff₀ rightPositive).mp
    rw [lowerExact, lowerRecurrence]
    apply add_le_add ((div_le_iff₀ leftPositive).mpr ?_) lowerIntegral
    simpa only [mul_comm] using (previous capacity).2

#print axioms normalizedRosserMeanGap_cell_domination

end

end UnifiedSievePilot
