import SprintFinitePaidScoreGap
import SprintChordRow063OrdinaryVerified
import SprintChordRow063Closed
import SprintChord063SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow063 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (227 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 229 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow063_verified even left right)
    (sprintChordRow063_diagonal left right)
    (sprintChord063SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow063

end UnifiedSievePilot
