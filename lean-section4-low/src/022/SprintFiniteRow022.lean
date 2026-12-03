import SprintFinitePaidScoreGap
import SprintFiniteCap71WideRoot
import SprintFiniteHighCap71WidePayment
import SprintLowOrdinaryEarlyActual
import SprintRows022023PrincipalPhysical
import SprintRows022023Spectrum

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintFiniteRow022 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4547 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4559 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have wideLeft : (4547 / 100 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have wideRight : log (N : ℝ) ≤ (4571 / 100 : ℝ) := by linarith only [right]
  have logPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at logPositive)
  obtain ⟨cutoffLower, cutoffUpper, _, _⟩ := sprintFiniteCap71_wide wideLeft wideRight
  have root := sprintFiniteCap71Wide_root_pruned_lower_GRH even wideLeft wideRight
  have high := sprintFiniteHigh022_actualHighPayment left right
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow022_actualScore_of_prices even left right cutoffLower cutoffUpper root high)
    (sprintRows022023_diagonal_GRH wideLeft wideRight)
    (sprintRows022023Spectrum_row positive
      (by convert wideLeft using 1 <;> norm_num) (by convert wideRight using 1 <;> norm_num))
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow022

end UnifiedSievePilot
