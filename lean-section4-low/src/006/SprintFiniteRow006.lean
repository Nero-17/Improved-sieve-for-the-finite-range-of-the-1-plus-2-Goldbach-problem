import SprintFinitePaidScoreGap
import SprintLowOrdinary005006Actual
import SprintRow006PrincipalFinal
import SprintRows004To006Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow006 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4343 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 871 / 20) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (43.43 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 43.55 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow006_actualScore_GRH even left (by linarith only [right]))
    (sprintRow006Principal_diagonal_GRH physicalLeft physicalRight)
    (sprintRow006Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow006

end UnifiedSievePilot
