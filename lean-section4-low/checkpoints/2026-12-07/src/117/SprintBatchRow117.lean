import SprintSecantWideRow117

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow117 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (161 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (81 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow117
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow117

end UnifiedSievePilot
