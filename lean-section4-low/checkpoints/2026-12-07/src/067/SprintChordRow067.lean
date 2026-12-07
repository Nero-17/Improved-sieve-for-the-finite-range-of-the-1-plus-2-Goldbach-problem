import SprintFinitePaidScoreGap
import SprintChordRow067OrdinaryVerified
import SprintChordRow067Closed
import SprintChord067SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow067 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (58 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 175 / 3) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow067_verified even left right)
    (sprintChordRow067_diagonal left right)
    (sprintChord067SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow067

end UnifiedSievePilot
