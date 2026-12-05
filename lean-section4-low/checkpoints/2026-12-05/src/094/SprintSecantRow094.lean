import SprintFinitePaidScoreGap
import SprintSecantRow094APClosed
import SprintRow094SwitchedPrincipalPhysical
import SprintRow094SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow094 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (69 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 139 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow094_score_GRH even left right)
    (sprintSecantRow094_diagonal left right)
    (sprintRow094SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow094

end UnifiedSievePilot
