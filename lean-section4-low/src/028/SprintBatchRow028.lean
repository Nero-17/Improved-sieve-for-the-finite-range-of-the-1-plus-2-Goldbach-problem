import UnifiedSieveSample4643_4667

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchRow028 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4643 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4667 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have canonicalEndpoint := UnifiedSievePilot.unifiedSieveSample_4643_4667
    (N := N) even (by convert left using 1 <;> norm_num)
    (by convert right using 1 <;> norm_num)
  exact canonicalEndpoint

#print axioms sprintBatchRow028

end UnifiedSievePilot
