import SprintFinitePaidScoreGap
import SprintChordRow044OrdinaryVerified
import SprintChordNextSwitchedPrincipalClosed
import SprintChord044SwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual strict sieve gap and representation on the second chord row. -/
theorem sprintChordRow044 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (403 / 8 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 203 / 4) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChordRow044_verified even left right)
    (sprintChord50375_5075_diagonal left right)
    (sprintChord044SwitchedSpectrum_verifiedRow positive left right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow044

end UnifiedSievePilot
