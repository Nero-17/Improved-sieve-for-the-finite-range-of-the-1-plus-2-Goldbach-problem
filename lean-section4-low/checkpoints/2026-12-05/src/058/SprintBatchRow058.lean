import SprintChordRow058

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow058 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (55 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (443 / 8 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow058
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow058

end UnifiedSievePilot
