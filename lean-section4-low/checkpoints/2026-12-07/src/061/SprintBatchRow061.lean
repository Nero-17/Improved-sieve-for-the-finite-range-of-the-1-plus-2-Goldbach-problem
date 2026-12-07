import SprintChordRow061

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow061 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (449 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (451 / 8 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow061
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow061

end UnifiedSievePilot
