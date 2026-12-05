import SprintFinitePaidScoreGap
import SprintChordRow049OrdinaryVerified
import SprintChordContinuationClosed
import SprintChord049SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow049 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (52 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 209 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow049_verified even left right)
    (sprintChord52_5225_diagonal left right)
    (sprintChord049SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow049

end UnifiedSievePilot
