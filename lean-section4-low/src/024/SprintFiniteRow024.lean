import SprintFinitePaidScoreGap
import SprintFiniteRow024OrdinaryRoot
import SprintLowOrdinary024Actual
import SprintRow024PrincipalPhysical
import SprintFiniteSwitchedSpectrum024

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual scores for the published row that straddles the prime-73 cutoff. -/
theorem sprintFiniteRow024 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4571 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4583 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have logPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at logPositive)
  have leftDecimal : (45.71 : ℝ) ≤ log (N : ℝ) := by
    convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ (45.83 : ℝ) := by
    convert right using 1 <;> norm_num
  have root : (0.995 : ℝ) * sieveScale N ≤ ordinaryPrunedSievedColumn N 1 ordinaryPilotPruningBases :=
    (mul_le_mul_of_nonneg_right (by norm_num : (0.995 : ℝ) ≤ 0.997489) (sieveScale_pos positive).le).trans
      (sprintFinite024_root_pruned_lower_GRH even left right)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinaryLow024_actualScore_of_rootLower even left right root)
    (sprintRow024_diagonal_GRH left right)
    (sprintFiniteSwitchedSpectrum024_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow024

end UnifiedSievePilot
