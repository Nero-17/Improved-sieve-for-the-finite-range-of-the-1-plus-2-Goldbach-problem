import SprintFinitePaidScoreGap
import SprintChordRow057OrdinaryVerified
import SprintChordRow057Closed
import SprintChord057SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow057 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (164 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 55) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow057_verified even left right)
    (sprintChordRow057_diagonal left right)
    (sprintChord057SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow057

end UnifiedSievePilot
