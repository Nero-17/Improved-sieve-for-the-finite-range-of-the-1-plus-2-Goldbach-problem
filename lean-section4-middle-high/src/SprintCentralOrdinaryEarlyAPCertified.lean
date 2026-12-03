import SprintCentralOrdinaryEarlyAPClosed
import SprintCentralOrdinaryEarlyFrozenTotals

namespace UnifiedSievePilot

open Real ChenSections

noncomputable section

/-- The initial ordinary AP input of the central range theorem, with the
three frozen totals obtained directly from their checked rows. -/
theorem centralOrdinaryEarly_signed_actual [GeneralizedRiemannHypothesis]
    {N : ℕ} (even : Even N) (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    -((0.00908610 + (log (N : ℝ) - 90) / 18 * (0.01217801 - 0.00908610)) * sieveScale N) ≤
      centralSignedOrdinaryAPError N :=
  centralOrdinaryEarly_signed_of_frozen_totals centralEarlyFrozenTotals.1 centralEarlyFrozenTotals.2.1
    centralEarlyFrozenTotals.2.2 even lower upper

#print axioms centralOrdinaryEarly_signed_actual

end
end UnifiedSievePilot
