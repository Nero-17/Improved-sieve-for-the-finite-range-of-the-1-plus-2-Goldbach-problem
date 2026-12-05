import SprintChordRow053

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow053 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (160 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (161 / 3 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow053
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow053

end UnifiedSievePilot
