import SprintChordRow070

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow070 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (59 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (178 / 3 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow070
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow070

end UnifiedSievePilot
