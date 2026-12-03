import SprintFinitePaidScoreGap
import SprintChordRow046OrdinaryVerified
import SprintChordRow046SwitchedPrincipalClosed
import SprintChord046SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow046 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (51 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 205 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow046_verified even left right)
    (sprintChord51_5125_diagonal left right)
    (sprintChord046SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow046

end UnifiedSievePilot
