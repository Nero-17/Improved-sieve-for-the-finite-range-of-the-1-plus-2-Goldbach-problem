import SprintFinitePaidScoreGap
import SprintLowOrdinary015Actual
import SprintRow015PrincipalFinal
import SprintRows014015SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow015 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4463 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4475 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (44.63 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.75 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow015_actualScore_GRH even left right)
    (sprintRow015Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow015Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow015

end UnifiedSievePilot
