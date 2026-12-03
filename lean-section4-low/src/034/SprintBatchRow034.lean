import SprintFiniteRow034

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow034 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4787 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4811 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow034
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow034

end UnifiedSievePilot
