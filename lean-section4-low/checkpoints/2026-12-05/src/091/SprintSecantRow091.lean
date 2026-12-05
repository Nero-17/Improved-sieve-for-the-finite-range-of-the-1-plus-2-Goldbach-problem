import SprintFinitePaidScoreGap
import SprintSecantRow091APClosed
import SprintRow091SwitchedPrincipalPhysical
import SprintRow091SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow091 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (135 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 68) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow091_score_GRH even left right)
    (sprintSecantRow091_diagonal left right)
    (sprintRow091SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow091

end UnifiedSievePilot
