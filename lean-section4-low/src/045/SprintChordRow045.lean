import SprintFinitePaidScoreGap
import SprintChordRow045OrdinaryVerified
import SprintChordRow045SwitchedPrincipalClosed
import SprintChord045SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow045 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (203 / 4 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 51) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow045_verified even left right)
    (sprintChord5075_51_diagonal left right)
    (sprintChord045SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow045

end UnifiedSievePilot