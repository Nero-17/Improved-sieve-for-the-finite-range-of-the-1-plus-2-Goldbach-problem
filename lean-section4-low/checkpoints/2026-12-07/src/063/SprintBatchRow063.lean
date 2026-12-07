import SprintChordRow063

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow063 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (227 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (229 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow063
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow063

end UnifiedSievePilot
