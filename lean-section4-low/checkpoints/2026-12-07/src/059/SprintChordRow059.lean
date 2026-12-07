import SprintFinitePaidScoreGap
import SprintChordRow059OrdinaryVerified
import SprintChordRow059Closed
import SprintChord059SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow059 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (443 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 223 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow059_verified even left right)
    (sprintChordRow059_diagonal left right)
    (sprintChord059SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow059

end UnifiedSievePilot
