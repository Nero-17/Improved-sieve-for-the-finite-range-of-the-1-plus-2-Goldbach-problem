import SprintSecantWideRow113

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow113 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (157 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (79 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow113
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow113

end UnifiedSievePilot
