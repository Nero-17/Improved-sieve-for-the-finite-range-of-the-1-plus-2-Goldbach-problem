import SprintFiniteRow031Assembly
import SprintFiniteHigh031Payment

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow031 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4715 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4739 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N :=
  sprintFiniteRow031_of_high even left right (sprintFiniteHigh031_actualHighPayment left right)

#print axioms sprintFiniteRow031

end UnifiedSievePilot
