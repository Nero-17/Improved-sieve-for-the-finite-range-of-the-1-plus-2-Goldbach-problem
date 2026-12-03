import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def rosserLevelTested (startsTested : Bool) (position : ℕ) : Prop :=
  position % 2 = if startsTested then 0 else 1

def rosserTestValue {rank : ℕ} (labels : Fin (rank + 1) → ℝ)
    (position : Fin (rank + 1)) : ℝ :=
  (∑ earlier : Fin (rank + 1), if earlier < position then labels earlier else 0) +
    3 * labels position

/-- The unrestricted continuous first-rejection domain, for exactly `rank+1`
labels. Every prior tested position passes and the final tested one fails.
The top face has Lebesgue measure zero and is represented by a strict bound. -/
def continuousFirstRejectionDomain (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) : Set (Fin (rank + 1) → ℝ) :=
  {labels | (∀ i, labels i ∈ Ico lower upper) ∧ StrictAnti labels ∧
    (∀ position : Fin (rank + 1), (position : ℕ) < rank → rosserLevelTested startsTested position →
      rosserTestValue labels position < level) ∧
    rosserLevelTested startsTested rank ∧ level ≤ rosserTestValue labels (Fin.last rank)}

def continuousFirstRejectionDensity (rank : ℕ) (labels : Fin (rank + 1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ position : Fin rank, (labels position.castSucc)⁻¹) *
    (labels (Fin.last rank) ^ 2)⁻¹)

def continuousFirstRejectionAtRank (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) : ℝ≥0∞ :=
  ∫⁻ labels in continuousFirstRejectionDomain startsTested rank level lower upper,
    continuousFirstRejectionDensity rank labels

def continuousFirstRejectionMass (startsTested : Bool) (level lower upper : ℝ) : ℝ≥0∞ :=
  ∑' rank, continuousFirstRejectionAtRank startsTested rank level lower upper

theorem measurable_rosserTestValue {rank : ℕ} (position : Fin (rank + 1)) :
    Measurable (fun labels => rosserTestValue labels position) := by
  unfold rosserTestValue
  fun_prop

theorem measurable_continuousFirstRejectionDomain (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) :
    MeasurableSet (continuousFirstRejectionDomain startsTested rank level lower upper) := by
  classical
  let bounds : Set (Fin (rank + 1) → ℝ) := Set.univ.pi fun _ => Ico lower upper
  let decreasing : Set (Fin (rank + 1) → ℝ) := ⋂ first : Fin (rank + 1), ⋂ second : Fin (rank + 1),
    if first < second then {labels | labels second < labels first} else Set.univ
  let earlyPasses : Set (Fin (rank + 1) → ℝ) := ⋂ position : Fin (rank + 1),
    if (position : ℕ) < rank ∧ rosserLevelTested startsTested position then
      {labels | rosserTestValue labels position < level} else Set.univ
  let finalFails : Set (Fin (rank + 1) → ℝ) :=
    {labels | level ≤ rosserTestValue labels (Fin.last rank)}
  have boundMeasurable : MeasurableSet bounds := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have decreasingMeasurable : MeasurableSet decreasing := by
    apply MeasurableSet.iInter
    intro first
    apply MeasurableSet.iInter
    intro second
    split
    · exact measurableSet_lt (measurable_pi_apply second) (measurable_pi_apply first)
    · exact MeasurableSet.univ
  have earlyMeasurable : MeasurableSet earlyPasses := by
    apply MeasurableSet.iInter
    intro position
    split
    · exact measurableSet_lt (measurable_rosserTestValue position) measurable_const
    · exact MeasurableSet.univ
  have finalMeasurable : MeasurableSet finalFails :=
    measurableSet_le measurable_const (measurable_rosserTestValue (Fin.last rank))
  by_cases tested : rosserLevelTested startsTested rank
  · have same : continuousFirstRejectionDomain startsTested rank level lower upper =
        bounds ∩ (decreasing ∩ (earlyPasses ∩ finalFails)) := by
      ext labels
      simp only [continuousFirstRejectionDomain, mem_ofPred_eq, tested, true_and,
        mem_inter_iff, bounds, mem_univ_pi, decreasing, earlyPasses, finalFails, mem_iInter]
      constructor
      · rintro ⟨bound, order, earlier, lastFails⟩
        exact ⟨bound, fun first second => by split <;> simp_all [StrictAnti], fun position => by
          split <;> simp_all, lastFails⟩
      · rintro ⟨bound, order, earlier, lastFails⟩
        refine ⟨bound, ?_, ?_, lastFails⟩
        · intro first second lessThan
          simpa only [if_pos lessThan, mem_ofPred_eq] using order first second
        · intro position earlierThanLast testedPosition
          simpa only [if_pos (And.intro earlierThanLast testedPosition), mem_ofPred_eq] using earlier position
    rw [same]
    exact boundMeasurable.inter (decreasingMeasurable.inter (earlyMeasurable.inter finalMeasurable))
  · have empty : continuousFirstRejectionDomain startsTested rank level lower upper = ∅ := by
      ext labels
      simp [continuousFirstRejectionDomain, tested]
    rw [empty]
    exact MeasurableSet.empty

theorem measurable_continuousFirstRejectionDensity (rank : ℕ) :
    Measurable (continuousFirstRejectionDensity rank) := by
  unfold continuousFirstRejectionDensity
  fun_prop

theorem continuousFirstRejectionDomain_mono (startsTested : Bool) (rank : ℕ) (level : ℝ)
    {lower narrowerLower upper narrowerUpper : ℝ}
    (left : lower ≤ narrowerLower) (right : narrowerUpper ≤ upper) :
    continuousFirstRejectionDomain startsTested rank level narrowerLower narrowerUpper ⊆
      continuousFirstRejectionDomain startsTested rank level lower upper := by
  intro labels membership
  obtain ⟨bounds, ordered, passing, tested, rejected⟩ := membership
  exact ⟨fun i => ⟨left.trans (bounds i).1, (bounds i).2.trans_le right⟩,
    ordered, passing, tested, rejected⟩

/-- A higher lower cutoff shrinks both the ordinary rejection domains and
the marked upper rejection domains, at each fixed level. -/
theorem continuousFirstRejectionMass_mono (startsTested : Bool) (level : ℝ)
    {lower narrowerLower upper narrowerUpper : ℝ}
    (left : lower ≤ narrowerLower) (right : narrowerUpper ≤ upper) :
    continuousFirstRejectionMass startsTested level narrowerLower narrowerUpper ≤
      continuousFirstRejectionMass startsTested level lower upper := by
  unfold continuousFirstRejectionMass continuousFirstRejectionAtRank
  exact tsum_le_tsum fun rank =>
    lintegral_mono_set (continuousFirstRejectionDomain_mono startsTested rank level left right)

theorem continuousFirstRejectionMass_toReal_mono (startsTested : Bool) (level : ℝ)
    {lower narrowerLower upper narrowerUpper : ℝ}
    (left : lower ≤ narrowerLower) (right : narrowerUpper ≤ upper)
    (finite : continuousFirstRejectionMass startsTested level lower upper ≠ ⊤) :
    (continuousFirstRejectionMass startsTested level narrowerLower narrowerUpper).toReal ≤
      (continuousFirstRejectionMass startsTested level lower upper).toReal :=
  ENNReal.toReal_mono finite (continuousFirstRejectionMass_mono startsTested level left right)

#print axioms continuousFirstRejectionMass_mono
#print axioms continuousFirstRejectionMass_toReal_mono
#print axioms measurable_continuousFirstRejectionDomain

end

end UnifiedSievePilot
