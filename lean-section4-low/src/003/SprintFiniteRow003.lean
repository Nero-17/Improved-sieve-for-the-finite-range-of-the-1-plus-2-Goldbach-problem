import SprintFinitePaidScoreGap
import SprintLowOrdinary003Actual
import SprintRow003PrincipalFinal
import SprintRows001To003Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow003 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4307 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4319 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow003_actualScore_GRH even left right)
    (sprintRow003Principal_diagonal_GRH (by linarith only [left]) (by linarith only [right]))
    (sprintRows001To003Spectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow003

end UnifiedSievePilot
