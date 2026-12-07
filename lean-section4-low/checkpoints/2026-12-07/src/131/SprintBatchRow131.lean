import SprintSecantWideRow131

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow131 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (175 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (88 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow131
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow131

end UnifiedSievePilot
