import SprintFiniteRow008

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow008 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4379 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4391 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow008
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow008

end UnifiedSievePilot
