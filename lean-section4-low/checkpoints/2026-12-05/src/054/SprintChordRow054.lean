import SprintFinitePaidScoreGap
import SprintChordRow054OrdinaryVerified
import SprintChordRow054Closed
import SprintChord054SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow054 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (161 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 54) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow054_verified even left right)
    (sprintChord5366_54_diagonal left right)
    (sprintChord054SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow054

end UnifiedSievePilot
