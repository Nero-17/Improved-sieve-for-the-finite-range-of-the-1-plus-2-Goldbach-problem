import SprintSecantWideRow109

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow109 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (153 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (77 / 1 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintSecantWideRow109
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow109

end UnifiedSievePilot
