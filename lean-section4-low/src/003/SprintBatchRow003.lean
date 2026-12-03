import SprintFiniteRow003

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow003 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4307 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4319 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow003
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow003

end UnifiedSievePilot
