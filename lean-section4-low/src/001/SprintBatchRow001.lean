import SprintFiniteRow001

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow001 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4283 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (859 / 20 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow001
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow001

end UnifiedSievePilot
