import SprintFinitePaidScoreGap
import SprintSecantRow087APClosed
import SprintRow087SwitchedPrincipalPhysical
import SprintRow087SwitchedSpectrumFinal

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintSecantRow087 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (131 / 2 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 66) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (65.5 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantRow087_score_GRH even left right)
    (sprintSecantRow087_diagonal left right)
    (sprintRow087SwitchedSpectrum_row positive leftDecimal right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintSecantRow087

end UnifiedSievePilot
