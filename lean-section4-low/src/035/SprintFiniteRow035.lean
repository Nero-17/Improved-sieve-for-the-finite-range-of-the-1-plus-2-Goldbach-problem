import SprintFinitePaidScoreGap
import SprintFiniteRow035Ordinary
import SprintRow035DiagonalClosed
import SprintRow035Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow035 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4811 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4835 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (48.11 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 48.35 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow035_ordinaryScore even left right)
    (sprintRow035Diagonal_row physicalLeft physicalRight)
    (sprintRow035Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow035

end UnifiedSievePilot
