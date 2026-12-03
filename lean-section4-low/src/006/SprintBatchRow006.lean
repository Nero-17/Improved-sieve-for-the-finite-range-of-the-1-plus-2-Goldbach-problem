import SprintFiniteRow006

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow006 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4343 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (871 / 20 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow006
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow006

end UnifiedSievePilot
