import SprintFinitePaidScoreGap
import SprintLowOrdinary009Actual
import SprintRow009PrincipalFinal
import SprintRow009SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual sieve gap and representation on the first pure cap-61 cell. -/
theorem sprintFiniteRow009 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4391 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4403 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (43.91 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 44.03 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow009_actualScore_GRH even left right)
    (sprintRow009Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow009Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow009

end UnifiedSievePilot
