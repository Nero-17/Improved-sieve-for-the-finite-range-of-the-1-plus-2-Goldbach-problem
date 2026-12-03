import SprintFinitePaidScoreGap
import SprintFiniteRow011
import SprintLowOrdinary012Actual
import SprintRow012PrincipalFinal
import SprintRows012013SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow012 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4427 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4439 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (44.27 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.39 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow012_actualScore_GRH even left right)
    (sprintRow012Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow012Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

theorem sprintBatchRows009To012 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4391 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4439 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  by_cases first : log (N : ℝ) ≤ (4427 / 100 : ℝ)
  · exact sprintBatchRows009To011 even left first
  · exact sprintFiniteRow012 even (le_of_not_ge first) right

#print axioms sprintFiniteRow012
#print axioms sprintBatchRows009To012

end UnifiedSievePilot