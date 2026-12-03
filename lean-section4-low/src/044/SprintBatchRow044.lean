import SprintChordRow044

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow044 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (403 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (203 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow044
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow044

end UnifiedSievePilot
