import SprintFinitePaidScoreGap
import SprintLowOrdinary008Actual
import SprintRow008PrincipalFinal
import SprintRow008SpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow008 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4379 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4391 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (43.79 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 43.91 := by convert right using 1 <;> norm_num
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow008_actualScore_GRH even left right)
    (sprintRow008Principal_diagonal_GRH leftDecimal rightDecimal)
    (sprintRow008Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow008

end UnifiedSievePilot
