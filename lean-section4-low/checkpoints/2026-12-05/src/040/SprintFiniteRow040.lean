import SprintFinitePaidScoreGap
import SprintFiniteRow040OrdinaryActual
import SprintRow040DiagonalClosed
import SprintRow040SpectrumVerified

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow040 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4931 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 991 / 20) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (49.31 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 49.55 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow040_ordinary_GRH even physicalLeft physicalRight)
    (sprintRow040Diagonal_row physicalLeft physicalRight)
    (sprintRow040Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow040

end UnifiedSievePilot
