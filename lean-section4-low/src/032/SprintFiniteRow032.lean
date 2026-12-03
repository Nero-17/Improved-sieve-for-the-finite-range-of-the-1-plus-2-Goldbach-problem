import SprintFinitePaidScoreGap
import SprintFiniteRow032Ordinary
import SprintRow032DiagonalClosed
import SprintRow032Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow032 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4739 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4763 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (47.39 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 47.63 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow032_ordinaryScore even left right)
    (sprintRow032Diagonal_row physicalLeft physicalRight)
    (sprintRow032Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow032

end UnifiedSievePilot
