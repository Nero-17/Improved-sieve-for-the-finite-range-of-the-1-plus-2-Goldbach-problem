import SprintFiniteRowAssembly
import SprintFiniteHighFinal
import SprintLowOrdinaryMarkedCertified
import SprintFiniteSwitchedPrincipalCertificate
import SprintFiniteSwitchedSpectrumNextRow
import PilotFinitePsiBillion
import UnifiedSieveSample4643_4667

namespace UnifiedSievePilot

open Real ChenSections

/-- The physical ordinary and switched sieve scores for the published row 29. -/
theorem sprintFiniteRow029 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4667 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (4691 / 100 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have logPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at logPositive)
  have leftDecimal : (46.67 : ℝ) ≤ log (N : ℝ) := by
    convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ (46.91 : ℝ) := by
    convert right using 1 <;> norm_num
  have finiteTheta : SwitchedLongFiniteTheta := by
    intro x lower upper
    exact ChenSections.MiddleRevised.pilot_theta_signed_to_one_billion
      lower (by norm_num at upper ⊢; exact upper)
  have high : ordinaryPrunedHighMarkPayment N ordinaryPilotPruningBases ≤
      (0.209182684 : ℝ) * sieveScale N := by
    have coefficient : ((sprintFiniteHighBudget : ℝ) / (ordinaryHighPriceScale : ℝ)) ≤
        0.209182684 := by
      norm_num [sprintFiniteHighBudget, ordinaryHighPriceScale]
    exact (sprintFinite4667_4691_highPayment_le_GRH left right).trans
      (by simpa only [mul_comm (sieveScale N)] using
        mul_le_mul_of_nonneg_right coefficient (sieveScale_pos positive).le)
  exact sprintFinite4667_4691_actual_of_prices even left right
    (ordinaryNextFinite_lowMarkRefund_numeric positive even left right) high
    (sprintFinite4667_4691_diagonal leftDecimal rightDecimal finiteTheta switchedPilot_highTheta)
    (sprintFiniteSwitchedSpectrum_nextRow positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

#print axioms sprintFiniteRow029

end UnifiedSievePilot
