import SprintFinitePaidScoreGap
import SprintChordRow055OrdinaryVerified
import SprintChordRow055Closed
import SprintChord055SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow055 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (54 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 163 / 3) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow055_verified even left right)
    (sprintChordRow055_diagonal left right)
    (sprintChord055SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow055

end UnifiedSievePilot
