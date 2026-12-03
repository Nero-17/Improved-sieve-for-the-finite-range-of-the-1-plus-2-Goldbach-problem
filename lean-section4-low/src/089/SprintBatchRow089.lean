import SprintSecantRow089

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow089 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (133 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (67 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantRow089
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow089

end UnifiedSievePilot
