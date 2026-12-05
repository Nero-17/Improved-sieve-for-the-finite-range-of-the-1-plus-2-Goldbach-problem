import SprintFinitePaidScoreGap
import SprintChordRow051OrdinaryVerified
import SprintChordLaterClosed
import SprintChord051SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow051 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (105 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 53) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow051_verified even left right)
    (sprintChord525_53_diagonal left right)
    (sprintChord051SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow051

end UnifiedSievePilot
