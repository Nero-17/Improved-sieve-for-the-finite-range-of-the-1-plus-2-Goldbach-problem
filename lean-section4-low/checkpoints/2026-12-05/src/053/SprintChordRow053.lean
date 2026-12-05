import SprintFinitePaidScoreGap
import SprintChordRow053OrdinaryVerified
import SprintChordRow053Closed
import SprintChord053SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow053 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (160 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 161 / 3) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow053_verified even left right)
    (sprintChord5333_5366_diagonal left right)
    (sprintChord053SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow053

end UnifiedSievePilot
