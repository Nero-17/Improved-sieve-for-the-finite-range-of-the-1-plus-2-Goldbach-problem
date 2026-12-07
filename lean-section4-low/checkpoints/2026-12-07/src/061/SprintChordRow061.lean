import SprintFinitePaidScoreGap
import SprintChordRow061OrdinaryVerified
import SprintChordRow061Closed
import SprintChord061SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow061 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (449 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 451 / 8) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow061_verified even left right)
    (sprintChordRow061_diagonal left right)
    (sprintChord061SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow061

end UnifiedSievePilot
