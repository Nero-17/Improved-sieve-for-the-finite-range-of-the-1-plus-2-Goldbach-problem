import SprintFinitePaidScoreGap
import SprintLowOrdinary014Actual
import SprintRow014PrincipalFinal
import SprintRows014015SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow014 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4451 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4463 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (44.51 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.63 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow014_actualScore_GRH even left right)
    (sprintRow014Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow014Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow014

end UnifiedSievePilot
