import SprintFinitePaidScoreGap
import SprintSecantRow093APClosed
import SprintRow093SwitchedPrincipalPhysical
import SprintRow093SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow093 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (137 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 69) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow093_score_GRH even left right)
    (sprintSecantRow093_diagonal left right)
    (sprintRow093SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow093

end UnifiedSievePilot
