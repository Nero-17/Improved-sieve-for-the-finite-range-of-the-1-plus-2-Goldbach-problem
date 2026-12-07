import SprintFinitePaidScoreGap
import SprintChordRow066OrdinaryVerified
import SprintChordRow066Closed
import SprintChord066SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow066 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (231 / 4 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 58) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow066_verified even left right)
    (sprintChordRow066_diagonal left right)
    (sprintChord066SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow066

end UnifiedSievePilot
