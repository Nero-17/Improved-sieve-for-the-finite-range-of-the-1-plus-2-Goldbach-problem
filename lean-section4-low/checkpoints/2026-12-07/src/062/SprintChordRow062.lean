import SprintFinitePaidScoreGap
import SprintChordRow062OrdinaryVerified
import SprintChordRow062Closed
import SprintChord062SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow062 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (451 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 227 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow062_verified even left right)
    (sprintChordRow062_diagonal left right)
    (sprintChord062SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow062

end UnifiedSievePilot
