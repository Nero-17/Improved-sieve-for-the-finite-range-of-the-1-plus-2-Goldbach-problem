import SprintFinitePaidScoreGap
import SprintLowOrdinary001To003Actual
import SprintRow002PrincipalFinal
import SprintRows001To003Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow002 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (859 / 20 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4307 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow001To003_actualScore_GRH even (by linarith only [left]) (by linarith only [right]))
    (sprintRow002Principal_diagonal_GRH (by linarith only [left]) (by linarith only [right]))
    (sprintRows001To003Spectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow002

end UnifiedSievePilot
