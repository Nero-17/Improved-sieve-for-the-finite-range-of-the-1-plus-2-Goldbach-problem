import SprintFiniteRow041

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow041 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (991 / 20 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4979 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow041
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow041

end UnifiedSievePilot
