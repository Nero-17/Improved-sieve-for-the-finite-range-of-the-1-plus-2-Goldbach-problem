import SprintFinitePaidScoreGap
import SprintSecantRow095APClosed
import SprintRow095SwitchedPrincipalPhysical
import SprintRow095SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow095 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (139 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 70) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow095_score_GRH even left right)
    (sprintSecantRow095_diagonal left right)
    (sprintRow095SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow095

end UnifiedSievePilot
