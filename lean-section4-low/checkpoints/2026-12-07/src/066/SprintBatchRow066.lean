import SprintChordRow066

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow066 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (231 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (58 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow066
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow066

end UnifiedSievePilot
