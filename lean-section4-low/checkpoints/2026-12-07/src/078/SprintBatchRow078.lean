import SprintChordRow078

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow078 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (62 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (249 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow078
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow078

end UnifiedSievePilot
