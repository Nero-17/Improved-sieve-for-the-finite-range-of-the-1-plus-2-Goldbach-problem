import SprintSecantWideRow110

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow110 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (77 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (155 / 2 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow110
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow110

end UnifiedSievePilot
