import SprintFinitePaidScoreGap
import SprintFiniteHigh025Payment
import SprintLowOrdinary025Actual
import SprintRow025PrincipalPhysical
import SprintFiniteSwitchedSpectrum025

namespace UnifiedSievePilot

open Real ChenSections

/-- Actual sieve comparison and 1+2 representation on the published row 25. -/
theorem sprintFiniteRow025 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4583 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4595 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (45.83 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ (45.95 : ℝ) := by convert right using 1 <;> norm_num
  have high : ordinaryPrunedHighMarkPayment N ordinaryPilotPruningBases ≤
      (204770682 / 1000000000 : ℝ) * sieveScale N := by
    convert sprintFiniteHigh025_markPayment_le_GRH left right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow025_actualScore_of_highPrice even left right high)
    (sprintRow025_diagonal_GRH left right)
    (sprintFiniteSwitchedSpectrum025_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow025

end UnifiedSievePilot
