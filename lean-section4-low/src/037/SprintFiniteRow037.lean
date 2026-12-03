import SprintFinitePaidScoreGap
import SprintFiniteRow037OrdinaryActual
import SprintRow037DiagonalClosed
import SprintRow037SpectrumVerified

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow037 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4859 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4883 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (48.59 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 48.83 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow037_ordinary_GRH even physicalLeft physicalRight)
    (sprintRow037Diagonal_row physicalLeft physicalRight)
    (sprintRow037Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow037

end UnifiedSievePilot
