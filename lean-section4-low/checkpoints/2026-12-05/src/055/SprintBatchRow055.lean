import SprintChordRow055

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow055 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (54 / 1 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (163 / 3 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintChordRow055
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow055

end UnifiedSievePilot
