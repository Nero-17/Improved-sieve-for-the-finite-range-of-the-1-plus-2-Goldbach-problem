import SprintChordRow076

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow076 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (245 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (123 / 2 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow076
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow076

end UnifiedSievePilot
