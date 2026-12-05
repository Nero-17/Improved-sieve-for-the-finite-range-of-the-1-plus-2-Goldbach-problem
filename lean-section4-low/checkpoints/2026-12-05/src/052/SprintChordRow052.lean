import SprintFinitePaidScoreGap
import SprintChordRow052OrdinaryVerified
import SprintChordLaterClosed
import SprintChord052SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow052 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (53 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 160 / 3) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow052_verified even left right)
    (sprintChord53_5333_diagonal left right)
    (sprintChord052SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow052

end UnifiedSievePilot
