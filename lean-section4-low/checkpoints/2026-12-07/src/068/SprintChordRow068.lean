import SprintFinitePaidScoreGap
import SprintChordRow068OrdinaryVerified
import SprintChordRow068Closed
import SprintChord068SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow068 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (175 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 176 / 3) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow068_verified even left right)
    (sprintChordRow068_diagonal left right)
    (sprintChord068SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow068

end UnifiedSievePilot
