import SprintFiniteRow042

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow042 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4979 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (50 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow042
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow042

end UnifiedSievePilot
