import SprintSecantWideRow132

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow132 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (88 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (177 / 2 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow132
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow132

end UnifiedSievePilot
