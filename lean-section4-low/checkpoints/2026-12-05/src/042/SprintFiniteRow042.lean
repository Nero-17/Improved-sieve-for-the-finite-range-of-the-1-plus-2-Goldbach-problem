import SprintFinitePaidScoreGap
import SprintFiniteRow042OrdinaryActual
import SprintRow042DiagonalClosed
import SprintRow042SpectrumVerified

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow042 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4979 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 50) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (49.79 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow042_ordinary_GRH even physicalLeft right)
    (sprintRow042Diagonal_row physicalLeft right)
    (sprintRow042Spectrum_row positive physicalLeft right)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow042

end UnifiedSievePilot
