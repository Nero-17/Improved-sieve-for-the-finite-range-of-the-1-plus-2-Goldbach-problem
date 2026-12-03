import SprintFinitePaidScoreGap
import SprintLowOrdinary027ActualClosed
import SprintRow027PrincipalCertificate
import SprintFiniteSwitchedSpectrum027

namespace UnifiedSievePilot

open Real ChenSections

/-- The physical ordinary and switched sieve scores for the published row 27. -/
theorem sprintFiniteRow027 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4619 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4643 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have logPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at logPositive)
  have leftDecimal : (46.19 : ℝ) ≤ log (N : ℝ) := by
    convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ (46.43 : ℝ) := by
    convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow027_actualScore even left right)
    (sprintRow027_diagonal_GRH left right)
    (sprintFiniteSwitchedSpectrum027_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow027

end UnifiedSievePilot
