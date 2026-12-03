import SprintFiniteRow033

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow033 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4763 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4787 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.sprintFiniteRow033
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow033

end UnifiedSievePilot
