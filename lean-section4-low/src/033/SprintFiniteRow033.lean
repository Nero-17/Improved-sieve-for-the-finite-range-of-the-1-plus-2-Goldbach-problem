import SprintFinitePaidScoreGap
import SprintFiniteRow033Ordinary
import SprintRow033DiagonalClosed
import SprintRow033Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow033 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4763 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4787 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (47.63 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 47.87 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow033_ordinaryScore even left right)
    (sprintRow033Diagonal_row physicalLeft physicalRight)
    (sprintRow033Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow033

end UnifiedSievePilot
