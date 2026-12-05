import SprintSecantWideRow102

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow102 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (73 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (147 / 2 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow102
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow102

end UnifiedSievePilot
