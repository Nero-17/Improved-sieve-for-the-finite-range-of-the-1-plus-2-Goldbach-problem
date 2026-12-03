import SprintFiniteRow010

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow010 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4403 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (883 / 20 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow010
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow010

end UnifiedSievePilot
