import SprintFinitePaidScoreGap
import SprintFiniteHigh026Payment
import SprintLowOrdinary026Actual
import SprintRow026PrincipalPhysical
import SprintFiniteSwitchedSpectrum026

namespace UnifiedSievePilot

open Real ChenSections

/-- Actual sieve comparison and 1+2 representation on published row 26. -/
theorem sprintFiniteRow026 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4595 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4619 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (45.95 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ (46.19 : ℝ) := by convert right using 1 <;> norm_num
  have high : ordinaryPrunedHighMarkPayment N ordinaryPilotPruningBases ≤
      (209745235 / 1000000000 : ℝ) * sieveScale N := by
    convert sprintFiniteHigh026_markPayment_le_GRH left right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow026_actualScore_of_highPrice even left right high)
    (sprintRow026_diagonal_GRH left right)
    (sprintFiniteSwitchedSpectrum026_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow026

end UnifiedSievePilot
