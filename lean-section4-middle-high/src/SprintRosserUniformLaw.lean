import SprintRosserLargestAverage
import Mathlib.MeasureTheory.Constructions.Pi

namespace UnifiedSievePilot

open MeasureTheory

noncomputable section

/-- Insert one independent uniform draw at a prime absent from the existing
coordinate family. The codomain is the canonical finite product of draws. -/
def rosserMergeUniformDraw (prime : ℕ) (coordinates : Finset ℕ)
    (disjoint : Disjoint ({prime} : Finset ℕ) coordinates)
    (input : ℝ × (↥coordinates → ℝ)) :
    (↥(({prime} : Finset ℕ) ∪ coordinates) → ℝ) :=
  MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℝ) disjoint ((fun _ => input.1), input.2)

theorem measurePreserving_rosserMergeUniformDraw (prime : ℕ) (coordinates : Finset ℕ)
    (disjoint : Disjoint ({prime} : Finset ℕ) coordinates) :
    MeasurePreserving (rosserMergeUniformDraw prime coordinates disjoint)
      (rosserUnitDraw.prod (uniformLabelDraws coordinates))
      (uniformLabelDraws (({prime} : Finset ℕ) ∪ coordinates)) := by
  classical
  letI : Unique ↥({prime} : Finset ℕ) :=
    ⟨⟨⟨prime, Finset.mem_singleton_self prime⟩⟩,
      fun p => Subtype.ext (Finset.mem_singleton.mp p.property)⟩
  haveI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
  have first := (measurePreserving_funUnique rosserUnitDraw ↥({prime} : Finset ℕ)).symm
  have product := first.prod (MeasurePreserving.id (uniformLabelDraws coordinates))
  have merge := measurePreserving_piFinsetUnion disjoint (fun _ : ℕ => rosserUnitDraw)
  exact merge.comp product

#print axioms measurePreserving_rosserMergeUniformDraw

end

end UnifiedSievePilot
