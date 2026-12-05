import SprintSecantWideRow103

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow103 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (147 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (74 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow103
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow103

end UnifiedSievePilot
