import SprintFinitePaidScoreGap
import SprintChordRow050OrdinaryVerified
import SprintChordContinuationClosed
import SprintChord050SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow050 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (209 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 105 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow050_verified even left right)
    (sprintChord5225_525_diagonal left right)
    (sprintChord050SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow050

end UnifiedSievePilot
