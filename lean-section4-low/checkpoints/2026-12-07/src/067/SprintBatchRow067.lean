import SprintChordRow067

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow067 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (58 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (175 / 3 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow067
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow067

end UnifiedSievePilot
