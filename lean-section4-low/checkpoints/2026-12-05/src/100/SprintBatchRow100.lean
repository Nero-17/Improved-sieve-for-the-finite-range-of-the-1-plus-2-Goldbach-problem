import SprintSecantWideRow100

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow100 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (72 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (145 / 2 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow100
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow100

end UnifiedSievePilot
