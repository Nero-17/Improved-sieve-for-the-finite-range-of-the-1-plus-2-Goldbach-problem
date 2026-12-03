import SprintFiniteRow005

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow005 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4331 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4343 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow005
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow005

end UnifiedSievePilot
