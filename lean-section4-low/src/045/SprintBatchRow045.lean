import SprintChordRow045

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow045 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (203 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (51 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow045
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow045

end UnifiedSievePilot
