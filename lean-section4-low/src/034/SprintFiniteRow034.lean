import SprintFinitePaidScoreGap
import SprintFiniteRow034Ordinary
import SprintRow034DiagonalClosed
import SprintRow034Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow034 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4787 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4811 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (47.87 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 48.11 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow034_ordinaryScore even left right)
    (sprintRow034Diagonal_row physicalLeft physicalRight)
    (sprintRow034Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow034

end UnifiedSievePilot
