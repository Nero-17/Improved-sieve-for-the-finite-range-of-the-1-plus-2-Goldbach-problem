import SprintSecantRow091

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow091 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (135 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (68 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantRow091
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow091

end UnifiedSievePilot
