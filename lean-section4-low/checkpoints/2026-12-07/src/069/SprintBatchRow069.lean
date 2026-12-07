import SprintChordRow069

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow069 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (176 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (59 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow069
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow069

end UnifiedSievePilot
