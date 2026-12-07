import SprintFinitePaidScoreGap
import SprintChordRow072OrdinaryVerified
import SprintChordRow072Closed
import SprintChord072SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow072 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (179 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (60 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow072_verified even left right)
    (sprintChordRow072_diagonal left right)
    (sprintChord072SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow072

end UnifiedSievePilot
