import SprintFinitePaidScoreGap
import SprintSecantRow090APClosed
import SprintRow090SwitchedPrincipalPhysical
import SprintRow090SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow090 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (67 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 135 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow090_score_GRH even left right)
    (sprintSecantRow090_diagonal left right)
    (sprintRow090SwitchedSpectrum_row positive (by linarith only [left]) (by linarith only [right]))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow090

end UnifiedSievePilot
