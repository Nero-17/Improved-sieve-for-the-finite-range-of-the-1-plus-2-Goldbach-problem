import SprintFinitePaidScoreGap
import SprintChordRow075OrdinaryVerified
import SprintChordRow075Closed
import SprintChord075SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow075 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (61 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (245 / 4 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow075_verified even left right)
    (sprintChordRow075_diagonal left right)
    (sprintChord075SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow075

end UnifiedSievePilot
