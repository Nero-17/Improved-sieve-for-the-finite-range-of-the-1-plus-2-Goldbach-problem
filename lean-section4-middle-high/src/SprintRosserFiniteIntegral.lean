import SprintRosserRankMeasurable
import SprintRosserCapacity
import SprintRosserDepth
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 800000 in
private theorem measurable_rosserContinuation (startsTested : Bool) (rank : ℕ) (capacity : ℝ) :
    Measurable (fun label : ℝ => ENNReal.ofReal label⁻¹ *
      continuousFirstRejectionAtRank (!startsTested) rank (capacity - label) 1 label) := by
  have residual : Measurable (fun label : ℝ => (capacity - label, label)) := by fun_prop
  have continuation : Measurable (fun label : ℝ =>
      continuousFirstRejectionAtRank (!startsTested) rank (capacity - label) 1 label) := by
    change Measurable ((fun input : ℝ × ℝ =>
      continuousFirstRejectionAtRank (!startsTested) rank input.1 1 input.2) ∘
      (fun label : ℝ => (capacity - label, label)))
    exact (measurable_continuousFirstRejectionAtRank (!startsTested) rank 1 zero_le_one).comp residual
  have reciprocal : Measurable (fun label : ℝ => ENNReal.ofReal label⁻¹) := by
    exact ENNReal.measurable_ofReal.comp measurable_id.inv
  change Measurable ((fun input : ℝ≥0∞ × ℝ≥0∞ => input.1 * input.2) ∘
    (fun label : ℝ => (ENNReal.ofReal label⁻¹,
      continuousFirstRejectionAtRank (!startsTested) rank (capacity - label) 1 label)))
  exact measurable_mul.comp (reciprocal.prodMk continuation)

/-- The finite alternating recursion integrates exactly the actual decreasing
label domains, with one terminal reciprocal square and one reciprocal factor
for every earlier label. -/
theorem continuousFirstRejection_depthSum_eq_truncatedMass (depth : ℕ) (startsTested : Bool)
    (capacity top : ℝ) :
    (∑ rank ∈ Finset.range depth, continuousFirstRejectionAtRank startsTested rank capacity 1 top) =
      rosserTruncatedMass depth startsTested capacity top := by
  induction depth generalizing startsTested capacity top with
  | zero => simp [rosserTruncatedMass]
  | succ depth ih =>
    classical
    let active : Set ℝ := {label | startsTested = true → 3 * label < capacity}
    let continuation (label : ℝ) := ENNReal.ofReal label⁻¹ *
      rosserTruncatedMass depth (!startsTested) (capacity - label) label
    let terminal (label : ℝ) := if startsTested = true ∧ capacity ≤ 3 * label then
      ENNReal.ofReal ((label ^ 2)⁻¹) else 0
    have activeMeasurable : MeasurableSet active := by
      cases startsTested
      · simp [active]
      · simpa [active] using
          (measurableSet_lt (measurable_id.const_mul (3 : ℝ)) measurable_const :
            MeasurableSet {label : ℝ | 3 * label < capacity})
    have terminalMeasurable : Measurable terminal := by
      cases startsTested
      · simpa [terminal] using (measurable_const : Measurable fun _ : ℝ => (0 : ℝ≥0∞))
      · unfold terminal
        refine Measurable.ite ?_ (by fun_prop) measurable_const
        simpa using (measurableSet_le measurable_const (measurable_id.const_mul (3 : ℝ)) :
          MeasurableSet {label : ℝ | capacity ≤ 3 * label})
    have accepted : acceptedLargestLabel startsTested capacity 1 top = active ∩ Ico 1 top := by
      ext label
      simp [acceptedLargestLabel, active, and_comm]
    have atEachLabel (label : ℝ) :
        (∑ rank ∈ Finset.range depth, ENNReal.ofReal label⁻¹ *
          continuousFirstRejectionAtRank (!startsTested) rank (capacity - label) 1 label) =
        continuation label := by
      rw [← Finset.mul_sum, ih]
    have continued :
        (∑ rank ∈ Finset.range depth, continuousFirstRejectionAtRank startsTested (rank + 1) capacity 1 top) =
        ∫⁻ label in Ico (1 : ℝ) top, active.indicator continuation label := by
      simp_rw [continuousFirstRejectionAtRank_succ startsTested _ capacity 1 top zero_le_one, accepted]
      rw [← lintegral_finsetSum _ (fun rank _ => measurable_rosserContinuation startsTested rank capacity)]
      simp_rw [atEachLabel]
      rw [← Measure.restrict_restrict activeMeasurable, ← lintegral_indicator activeMeasurable]
    rw [Finset.sum_range_succ', continued, continuousFirstRejectionAtRank_zero]
    change (∫⁻ label in Ico (1 : ℝ) top, active.indicator continuation label) +
      (∫⁻ label in Ico (1 : ℝ) top, terminal label) = _
    rw [add_comm, ← lintegral_add_left terminalMeasurable]
    rw [setLIntegral_congr (Ico_ae_eq_Icc : (Ico (1 : ℝ) top) =ᵐ[volume] Icc 1 top)]
    rw [rosserTruncatedMass]
    apply lintegral_congr
    intro label
    cases startsTested
    · simp [active, continuation, terminal, one_div]
    · by_cases stops : capacity ≤ 3 * label
      · simp [active, continuation, terminal, stops, not_lt.mpr stops, one_div]
      · simp [active, continuation, terminal, stops, lt_of_not_ge stops, one_div]

/-- A sufficiently deep recursion encloses no spurious terms. This is an
identity with the full real-variable first-rejection series, not a numerical
recursion fitted to endpoints. -/
theorem continuousFirstRejectionMass_eq_truncatedMass (depth : ℕ) (startsTested : Bool)
    (capacity top : ℝ) (depthAtLeastTwo : 2 ≤ depth) (levelFits : capacity ≤ (depth : ℝ) + 1) :
    continuousFirstRejectionMass startsTested capacity 1 top =
      rosserTruncatedMass depth startsTested capacity top := by
  rw [continuousFirstRejectionMass_eq_depthSum startsTested depth capacity 1 top zero_le_one
    depthAtLeastTwo (by simpa using levelFits), continuousFirstRejection_depthSum_eq_truncatedMass]

#print axioms continuousFirstRejection_depthSum_eq_truncatedMass
#print axioms continuousFirstRejectionMass_eq_truncatedMass

end

end UnifiedSievePilot
