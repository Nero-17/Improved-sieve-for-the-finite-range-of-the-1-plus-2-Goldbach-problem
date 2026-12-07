import SprintFinitePaidScoreGap
import SprintChordRow065OrdinaryVerified
import SprintChordRow065Closed
import SprintChord065SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintChordRow065 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (115 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 231 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow065_verified even left right)
    (sprintChordRow065_diagonal left right)
    (sprintChord065SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow065

end UnifiedSievePilot
