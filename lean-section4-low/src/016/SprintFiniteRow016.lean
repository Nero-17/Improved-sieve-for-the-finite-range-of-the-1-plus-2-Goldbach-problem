import SprintFinitePaidScoreGap
import SprintLowOrdinary016Actual
import SprintRow016PrincipalFinal
import SprintRows016017SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow016 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (179 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4487 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow016_actualScore_GRH even (by linarith only [left]) (by linarith only [right]))
    (sprintRow016Principal_diagonal_GRH (by linarith only [left]) (by linarith only [right]))
    (sprintRows016017Spectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow016

end UnifiedSievePilot
