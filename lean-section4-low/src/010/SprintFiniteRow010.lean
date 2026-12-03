import SprintFinitePaidScoreGap
import SprintFiniteRow009
import SprintLowOrdinary010Actual
import SprintRow010PrincipalFinal
import SprintRow010SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual sieve gap and representation on the second pure cap-61 cell. -/
theorem sprintFiniteRow010 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4403 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4415 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (44.03 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.15 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow010_actualScore_GRH even left right)
    (sprintRow010Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow010Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

theorem sprintBatchRows009To010 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4391 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4415 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  by_cases first : log (N : ℝ) ≤ (4403 / 100 : ℝ)
  · exact sprintFiniteRow009 even left first
  · exact sprintFiniteRow010 even (le_of_not_ge first) right

#print axioms sprintFiniteRow010
#print axioms sprintBatchRows009To010

end UnifiedSievePilot
