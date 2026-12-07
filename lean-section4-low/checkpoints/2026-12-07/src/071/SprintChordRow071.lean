import SprintFinitePaidScoreGap
import SprintChordRow071OrdinaryVerified
import SprintChordRow071Closed
import SprintChord071SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow071 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (178 / 3 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (179 / 3 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow071_verified even left right)
    (sprintChordRow071_diagonal left right)
    (sprintChord071SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow071

end UnifiedSievePilot
