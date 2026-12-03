import SprintFinitePaidScoreGap
import SprintFiniteRow036Ordinary
import SprintRow036DiagonalClosed
import SprintRow036Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow036 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4835 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4859 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (48.35 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 48.59 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow036_ordinaryScore even left right)
    (sprintRow036Diagonal_row physicalLeft physicalRight)
    (sprintRow036Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow036

end UnifiedSievePilot
