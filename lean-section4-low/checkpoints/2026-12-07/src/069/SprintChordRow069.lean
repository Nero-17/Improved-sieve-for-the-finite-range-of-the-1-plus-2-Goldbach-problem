import SprintFinitePaidScoreGap
import SprintChordRow069OrdinaryVerified
import SprintChordRow069Closed
import SprintChord069SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow069 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (176 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 59) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow069_verified even left right)
    (sprintChordRow069_diagonal left right)
    (sprintChord069SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow069

end UnifiedSievePilot
