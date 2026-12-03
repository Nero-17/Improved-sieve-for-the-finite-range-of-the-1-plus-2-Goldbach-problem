import SprintFinitePaidScoreGap
import SprintFiniteRow012
import SprintLowOrdinary013Actual
import SprintRow013PrincipalFinal
import SprintRows012013SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow013 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4439 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4451 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (44.39 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.51 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow013_actualScore_GRH even left right)
    (sprintRow013Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow013Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

theorem sprintBatchRows009To013 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4391 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4451 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  by_cases first : log (N : ℝ) ≤ (4439 / 100 : ℝ)
  · exact sprintBatchRows009To012 even left first
  · exact sprintFiniteRow013 even (le_of_not_ge first) right

#print axioms sprintFiniteRow013
#print axioms sprintBatchRows009To013

end UnifiedSievePilot