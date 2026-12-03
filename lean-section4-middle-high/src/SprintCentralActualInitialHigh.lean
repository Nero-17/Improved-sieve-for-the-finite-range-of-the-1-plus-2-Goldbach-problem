import SprintCentralActualSignedMargin
import SprintCentralOrdinaryHighMarkComplete
import SprintCentralOrdinaryInitialNormalizer
import SprintCentralWheelFinite

namespace UnifiedSievePilot

open ChenSections Finset Real

/-- The actual high-marked column on the stronger initial central interval. -/
theorem sprintCentralOrdinaryInitialHigh_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    ordinaryPrunedSievedColumn N mark ordinaryPilotPruningBases ≤
      (2 * exp eulerMascheroniConstant * (3 / 32) /
        (((mark : ℝ) - 1) * (0.485645 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  have info := (mem_filter.mp (mem_filter.mp member).1).2
  have above : exp ((21 / 80 : ℝ) * log (N : ℝ)) ≤ (mark : ℝ) :=
    (lt_of_not_ge (mem_filter.mp member).2).le
  have radius := (sprintCentralOrdinarySquareRadius_geometry lower above info.2.2).1
  rw [← sprintTailOrdinarySquareRadius_eq lengthPositive info.1.pos] at radius
  have wheel := sprintCentralOrdinaryWheel_mass (ceiling := exp ((3 / 32) * log (N : ℝ))) radius.le
  have basesBound : ordinaryPilotPruningBases.card ≤ 512 := by
    rw [ordinaryPilotPruningBases_card]
    decide
  exact sprintCentralOrdinaryHighMark_at_level lower member (by norm_num) le_rfl
    ordinaryPilotPruningBases ordinaryPilotPruningBases_prime basesBound wheel
    (by simpa only [show (0.485645 : ℝ) + 0.00001 = 0.485655 by norm_num] using
      centralOrdinary_initialMarkedNormalizer lower upper member)

/-- The initial central margin with the actual high columns and all priced
ordinary/switching terms. Only the signed distribution and integral data remain. -/
theorem central_actual_margin_initial_of_signed_AP_and_endpoints [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    {N : ℕ} (even : Even N) (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (signed : -((centralDistributionPrice (log (N : ℝ)) + 0.00205567) * sieveScale N) ≤
      centralOrdinaryRootAPError N ordinaryPilotPruningBases -
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
          centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N :=
  central_actual_margin_initial_of_signed_AP endpoints even lower upper signed
    (fun _ member => sprintCentralOrdinaryInitialHigh_GRH lower upper member)

#print axioms sprintCentralOrdinaryInitialHigh_GRH
#print axioms central_actual_margin_initial_of_signed_AP_and_endpoints

end UnifiedSievePilot
