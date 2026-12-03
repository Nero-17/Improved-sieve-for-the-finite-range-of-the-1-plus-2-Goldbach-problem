import SprintFinitePaidScoreGap
import SprintFiniteRow010
import SprintLowOrdinary011Actual
import SprintRow011PrincipalFinal
import SprintRow011SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual strict sieve difference and the representation on Row011. -/
theorem sprintFiniteRow011 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4415 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4427 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (44.15 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.27 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow011_actualScore_GRH even left right)
    (sprintRow011Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow011Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

theorem sprintBatchRows009To011 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4391 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4427 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  by_cases first : log (N : ℝ) ≤ (4415 / 100 : ℝ)
  · exact sprintBatchRows009To010 even left first
  · exact sprintFiniteRow011 even (le_of_not_ge first) right

#print axioms sprintFiniteRow011
#print axioms sprintBatchRows009To011

end UnifiedSievePilot
