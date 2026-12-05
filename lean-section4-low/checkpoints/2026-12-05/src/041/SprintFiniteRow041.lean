import SprintFinitePaidScoreGap
import SprintFiniteRow041OrdinaryActual
import SprintRow041DiagonalClosed
import SprintRow041SpectrumVerified

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow041 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (991 / 20 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4979 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (49.55 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 49.79 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow041_ordinary_GRH even physicalLeft physicalRight)
    (sprintRow041Diagonal_row physicalLeft physicalRight)
    (sprintRow041Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow041

end UnifiedSievePilot
