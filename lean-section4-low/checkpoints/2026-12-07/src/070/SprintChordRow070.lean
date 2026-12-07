import SprintFinitePaidScoreGap
import SprintChordRow070OrdinaryVerified
import SprintChordRow070Closed
import SprintChord070SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow070 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (59 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (178 / 3 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow070_verified even left right)
    (sprintChordRow070_diagonal left right)
    (sprintChord070SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow070

end UnifiedSievePilot
