import SprintSecantWideRow101

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow101 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (145 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (73 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow101
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow101

end UnifiedSievePilot
