import SprintRosserCellDomination
import SprintRosserPhysicalIntegrable
import SprintRosserRealModel

namespace UnifiedSievePilot

open MeasureTheory Set SprintCentralIntegral

noncomputable section

private theorem rosserRealMass_adjacent_Icc (phase : Bool) (capacity : ℝ) {left right : ℝ}
    (leftLe : 1 ≤ left) (ordered : left ≤ right) :
    rosserRealMass phase capacity right = rosserRealMass phase capacity left +
      ∫ label in Icc left right, rosserRealResponse phase capacity label := by
  rw [rosserRealMass_adjacent phase capacity leftLe ordered,
    intervalIntegral.integral_of_le ordered, setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Adding a genuine uniform-prime cell preserves domination by the concrete
Rosser masses. Its endpoints use the cutoff normalization with bottom one. -/
theorem normalizedRosserMeanGap_actualCell_domination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (density : ℕ → ℝ) (labels : Ω → ℕ → ℝ)
    (labelsMeasurable : ∀ p, Measurable (fun sample => labels sample p)) (largest : ℕ)
    (primes : List ℕ) (fresh : largest ∉ primes) (densitySmall : ∀ p ∈ largest :: primes, density p < 1)
    (densityPositive : 0 < density largest) {left : ℝ} (leftLe : 1 ≤ left) (capacity : ℝ) :
    let right := left / (1 - density largest)
    let draw := rosserCellLabel left (density largest)
    let gap := fun level => normalizedRosserMeanGap μ density labels level primes
    (∀ level, (gap level).1 ≤ left * rosserRealMass true level left ∧
      (gap level).2 ≤ left * rosserRealMass false level left) →
    let grown := normalizedRosserMeanGap (rosserUnitDraw.prod μ) density
      (rosserInsertDraw largest draw labels) capacity (largest :: primes)
    grown.1 ≤ right * rosserRealMass true capacity right ∧
      grown.2 ≤ right * rosserRealMass false capacity right := by
  intro right draw gap previous grown
  have leftPositive := zero_lt_one.trans_le leftLe
  obtain ⟨discreteUpper, discreteLower⟩ := normalizedRosserMeanGap_response_integrable
    μ density labels labelsMeasurable primes capacity (right := right) leftPositive
  have denominator := sub_pos.mpr (densitySmall largest (by simp))
  have ordered : left ≤ right := by
    apply (le_div_iff₀ denominator).mpr
    nlinarith only [mul_nonneg leftPositive.le densityPositive.le]
  have response (label : ℝ) :
      (if 3 * label < capacity then rosserRealMass false (capacity - label) label / label
        else 1 / label ^ 2) = rosserRealResponse true capacity label := by
    by_cases passes : 3 * label < capacity
    · simp [rosserRealResponse, passes, not_le.mpr passes]
    · simp [rosserRealResponse, passes, le_of_not_gt passes]
  refine normalizedRosserMeanGap_cell_domination μ density labels labelsMeasurable largest primes fresh
    densitySmall densityPositive leftPositive (rosserRealMass true) (rosserRealMass false) capacity
    previous ?_ discreteUpper discreteLower ?_ ?_ ?_ ?_
  · intro label membership
    exact ⟨rosserRealMass_nonneg _ _ _, rosserRealMass_nonneg _ _ _,
      actualContinuousRosserMass.tested_top _ leftLe (leftLe.trans membership.1) membership.1,
      actualContinuousRosserMass.untested_top _ leftLe (leftLe.trans membership.1) membership.1⟩
  · simp_rw [response]
    exact integrableOn_rosserRealResponse true capacity leftLe
  · exact integrableOn_rosserRealContinuation true capacity leftLe
  · simp_rw [response]
    exact rosserRealMass_adjacent_Icc true capacity leftLe ordered
  · exact rosserRealMass_adjacent_Icc false capacity leftLe ordered

#print axioms normalizedRosserMeanGap_actualCell_domination

end

end UnifiedSievePilot
