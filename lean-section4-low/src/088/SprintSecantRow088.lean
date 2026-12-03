import SprintFinitePaidScoreGap
import SprintSecantRow088APClosed
import SprintRow088SwitchedPrincipalTight
import SprintRow088SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow088 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (66 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 133 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow088_score_GRH even left right)
    (sprintSecantRow088_diagonal_tight left right)
    (sprintRow088SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow088

end UnifiedSievePilot
