import SprintChordRow049

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow049 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (52 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (209 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow049
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow049

end UnifiedSievePilot
