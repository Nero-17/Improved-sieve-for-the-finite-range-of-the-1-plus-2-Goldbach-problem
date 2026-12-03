import SprintFiniteRow013

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow013 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4439 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4451 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow013
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow013

end UnifiedSievePilot
