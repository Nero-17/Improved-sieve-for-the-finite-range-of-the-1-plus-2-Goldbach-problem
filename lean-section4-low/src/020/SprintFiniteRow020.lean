import SprintFinitePaidScoreGap
import SprintLowOrdinary020Actual
import SprintRow020PrincipalFinal
import SprintRows018020SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow020 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4523 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (907 / 20 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow020_actualScore_GRH even (by linarith only [left]) (by linarith only [right]))
    (sprintRow020Principal_diagonal_GRH (by linarith only [left]) (by linarith only [right]))
    (sprintRows018020Spectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow020

end UnifiedSievePilot
