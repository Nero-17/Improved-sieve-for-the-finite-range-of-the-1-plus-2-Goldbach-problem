import SprintChordRow059

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow059 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (443 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (223 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow059
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow059

end UnifiedSievePilot
