import SprintChordRow075

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow075 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (61 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (245 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow075
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow075

end UnifiedSievePilot
