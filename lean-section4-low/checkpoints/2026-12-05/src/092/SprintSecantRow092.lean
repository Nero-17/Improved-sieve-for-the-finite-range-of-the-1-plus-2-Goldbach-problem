import SprintFinitePaidScoreGap
import SprintSecantRow092APClosed
import SprintRow092SwitchedPrincipalPhysical
import SprintRow092SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow092 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (68 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 137 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow092_score_GRH even left right)
    (sprintSecantRow092_diagonal left right)
    (sprintRow092SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow092

end UnifiedSievePilot
