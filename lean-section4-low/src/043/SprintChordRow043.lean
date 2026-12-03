import SprintFinitePaidScoreGap
import SprintChordOrdinaryVerifiedRow
import SprintChordSwitchedPrincipalShortPrices
import SprintChordSwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual sieve gap for the first marked-square chord row. -/
theorem sprintChordRow043 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (50 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 403 / 8) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have rightDecimal : log (N : ℝ) ≤ 50.375 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryChord_verifiedRow even left right)
    (sprintChord50_50375_diagonal left right)
    (sprintChordSwitchedSpectrum_verifiedRow positive left rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintChordRow043

end UnifiedSievePilot
