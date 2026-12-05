import SprintFinitePaidScoreGap
import SprintChordRow056OrdinaryVerified
import SprintChordRow056Closed
import SprintChord056SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow056 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (163 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 164 / 3) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow056_verified even left right)
    (sprintChordRow056_diagonal left right)
    (sprintChord056SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow056

end UnifiedSievePilot
