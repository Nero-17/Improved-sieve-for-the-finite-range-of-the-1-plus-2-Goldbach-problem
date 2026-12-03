import SprintFiniteRow031

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow031 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (943 / 20 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4739 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow031
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow031

end UnifiedSievePilot
