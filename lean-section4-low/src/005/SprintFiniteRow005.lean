import SprintFinitePaidScoreGap
import SprintLowOrdinary005006Actual
import SprintRow005PrincipalFinal
import SprintRows004To006Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow005 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4331 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4343 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (43.31 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 43.43 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow005_actualScore_GRH even left right)
    (sprintRow005Principal_diagonal_GRH physicalLeft physicalRight)
    (sprintRow005Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow005

end UnifiedSievePilot
