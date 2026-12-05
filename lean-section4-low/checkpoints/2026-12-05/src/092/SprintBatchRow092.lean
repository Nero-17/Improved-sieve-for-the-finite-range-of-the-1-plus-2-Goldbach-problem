import SprintSecantRow092

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow092 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (68 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (137 / 2 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantRow092
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow092

end UnifiedSievePilot
