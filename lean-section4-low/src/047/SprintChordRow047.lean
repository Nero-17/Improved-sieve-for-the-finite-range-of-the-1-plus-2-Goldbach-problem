import SprintFinitePaidScoreGap
import SprintChordRow047OrdinaryVerified
import SprintChordRow047SwitchedPrincipalClosed
import SprintChord047SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow047 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (205 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 413 / 8) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow047_verified even left right)
    (sprintChord5125_51625_diagonal left right)
    (sprintChord047SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow047

end UnifiedSievePilot
