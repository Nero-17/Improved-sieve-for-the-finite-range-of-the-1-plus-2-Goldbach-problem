import SprintRosserIntegralSlice
import Mathlib.MeasureTheory.Measure.Prod

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The ranked volumes are jointly measurable in capacity and top, so they
can be integrated as the continuation charge at the next label. -/
theorem measurable_continuousFirstRejectionAtRank (startsTested : Bool) (rank : ℕ)
    (lower : ℝ) (_lowerNonnegative : 0 ≤ lower) :
    Measurable (fun p : ℝ × ℝ => continuousFirstRejectionAtRank startsTested rank p.1 lower p.2) := by
  classical
  let domain : Set ((ℝ × ℝ) × (Fin (rank + 1) → ℝ)) :=
    {input | input.2 ∈ continuousFirstRejectionDomain startsTested rank input.1.1 lower input.1.2}
  have coord (position : Fin (rank + 1)) :
      Measurable (fun input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) => input.2 position) :=
    (measurable_pi_apply position).comp measurable_snd
  have capacity : Measurable (fun input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) => input.1.1) :=
    measurable_fst.fst
  have top : Measurable (fun input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) => input.1.2) :=
    measurable_fst.snd
  have test (position : Fin (rank + 1)) :
      Measurable (fun input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) => rosserTestValue input.2 position) := by
    change Measurable ((fun labels => rosserTestValue labels position) ∘ Prod.snd)
    exact (measurable_rosserTestValue position).comp measurable_snd
  have testedFinal : MeasurableSet { input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) |
      rosserLevelTested startsTested rank } := by
    by_cases tested : rosserLevelTested startsTested rank <;> simp [tested]
  have domainMeasurable : MeasurableSet domain := by
    change MeasurableSet {input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) |
      (∀ i, input.2 i ∈ Ico lower input.1.2) ∧
      (∀ first second, first < second → input.2 second < input.2 first) ∧
      (∀ position : Fin (rank + 1), (position : ℕ) < rank →
        rosserLevelTested startsTested position → rosserTestValue input.2 position < input.1.1) ∧
      (rosserLevelTested startsTested rank ∧ input.1.1 ≤ rosserTestValue input.2 (Fin.last rank))}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter (fun i => ?_)).inter
      ((MeasurableSet.iInter (fun first => MeasurableSet.iInter (fun second => ?_))).inter
        ((MeasurableSet.iInter (fun position => ?_)).inter
          (testedFinal.inter (measurableSet_le capacity (test (Fin.last rank))))))
    · change MeasurableSet ({input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) | lower ≤ input.2 i} ∩
        {input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) | input.2 i < input.1.2})
      exact (measurableSet_le measurable_const (coord i)).inter (measurableSet_lt (coord i) top)
    · by_cases ordered : first < second
      · simpa [ordered] using measurableSet_lt (coord second) (coord first)
      · simp [ordered]
    · by_cases earlier : (position : ℕ) < rank
      · by_cases tested : rosserLevelTested startsTested position
        · simpa [earlier, tested] using measurableSet_lt (test position) capacity
        · simp [earlier, tested]
      · simp [earlier]
  have integrand : Measurable (fun input : (ℝ × ℝ) × (Fin (rank + 1) → ℝ) =>
      continuousFirstRejectionDensity rank input.2) :=
    (measurable_continuousFirstRejectionDensity rank).comp measurable_snd
  have joint := (integrand.indicator domainMeasurable).lintegral_prod_right'
    (ν := (volume : Measure (Fin (rank + 1) → ℝ)))
  convert joint using 1
  funext p
  unfold continuousFirstRejectionAtRank
  rw [← lintegral_indicator (measurable_continuousFirstRejectionDomain _ _ _ _ _)]
  rfl

#print axioms measurable_continuousFirstRejectionAtRank

end

end UnifiedSievePilot
