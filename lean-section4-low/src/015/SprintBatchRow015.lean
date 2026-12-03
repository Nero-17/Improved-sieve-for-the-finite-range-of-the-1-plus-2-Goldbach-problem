import SprintFiniteRow015

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow015 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4463 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (179 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow015
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow015

end UnifiedSievePilot
