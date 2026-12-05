import SprintFinitePaidScoreGap
import SprintFiniteRow039OrdinaryActual
import SprintRow039DiagonalClosed
import SprintRow039SpectrumVerified

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow039 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4907 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4931 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (49.07 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 49.31 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow039_ordinary_GRH even physicalLeft physicalRight)
    (sprintRow039Diagonal_row physicalLeft physicalRight)
    (sprintRow039Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow039

end UnifiedSievePilot
