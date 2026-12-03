import SprintFinitePaidScoreGap
import SprintFiniteRow038OrdinaryActual
import SprintRow038DiagonalClosed
import SprintRow038SpectrumVerified

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow038 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4883 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4907 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have physicalLeft : (48.83 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have physicalRight : log (N : ℝ) ≤ 49.07 := by linarith only [right]
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (sprintFiniteRow038_ordinary_GRH even physicalLeft physicalRight)
    (sprintRow038Diagonal_row physicalLeft physicalRight)
    (sprintRow038Spectrum_row positive physicalLeft physicalRight)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow038

end UnifiedSievePilot
