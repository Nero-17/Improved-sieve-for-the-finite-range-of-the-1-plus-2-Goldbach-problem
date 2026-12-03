import SprintFiniteRow036

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow036 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (967 / 20 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4859 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow036
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow036

end UnifiedSievePilot
