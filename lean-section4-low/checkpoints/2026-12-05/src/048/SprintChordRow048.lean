import SprintFinitePaidScoreGap
import SprintChordRow048OrdinaryVerified
import SprintChordContinuationClosed
import SprintChord048SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow048 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (413 / 8 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 52) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow048_verified even left right)
    (sprintChord51625_52_diagonal left right)
    (sprintChord048SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow048

end UnifiedSievePilot
