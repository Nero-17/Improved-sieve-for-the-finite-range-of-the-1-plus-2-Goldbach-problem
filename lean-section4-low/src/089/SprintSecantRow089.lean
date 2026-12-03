import SprintFinitePaidScoreGap
import SprintSecantRow089APClosed
import SprintRow089SwitchedPrincipalPhysical
import SprintRow089SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow089 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (133 / 2 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 67) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow089_score_GRH even left right)
    (sprintSecantRow089_diagonal left right)
    (sprintRow089SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow089

end UnifiedSievePilot
