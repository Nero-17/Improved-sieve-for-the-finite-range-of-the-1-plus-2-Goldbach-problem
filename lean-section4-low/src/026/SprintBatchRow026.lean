import SprintFiniteRow026

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow026 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (919 / 20 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4619 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow026
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow026

end UnifiedSievePilot
