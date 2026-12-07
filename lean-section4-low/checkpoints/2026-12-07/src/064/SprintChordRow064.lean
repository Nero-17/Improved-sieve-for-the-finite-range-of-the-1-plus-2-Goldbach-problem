import SprintFinitePaidScoreGap
import SprintChordRow064OrdinaryVerified
import SprintChordRow064Closed
import SprintChord064SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow064 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (229 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 115 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow064_verified even left right)
    (sprintChordRow064_diagonal left right)
    (sprintChord064SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow064

end UnifiedSievePilot
