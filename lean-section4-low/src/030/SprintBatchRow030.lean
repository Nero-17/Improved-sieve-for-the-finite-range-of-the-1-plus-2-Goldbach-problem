import SprintFiniteRow030

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow030 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4691 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (943 / 20 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow030
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow030

end UnifiedSievePilot
