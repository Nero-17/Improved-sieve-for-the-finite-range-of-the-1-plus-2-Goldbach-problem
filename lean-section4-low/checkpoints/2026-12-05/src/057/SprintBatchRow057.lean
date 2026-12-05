import SprintChordRow057

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow057 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (164 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (55 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow057
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow057

end UnifiedSievePilot
