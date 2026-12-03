import SprintCentralActualInitialHigh
import SprintCentralOrdinaryMiddleScalar
import SprintCentralOrdinaryEulerVolume

namespace UnifiedSievePilot

open ChenSections Finset Real

/-- The actual high-marked column from 108 through 285, with the true
Selberg cutoff denominator and the certified Euler volume. -/
theorem sprintCentralOrdinaryMiddleHigh_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    ordinaryPrunedSievedColumn N mark ordinaryPilotPruningBases ≤
      (2 * exp eulerMascheroniConstant * (3 / 32) /
        (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  have lengthLower : 90 ≤ log (N : ℝ) := by linarith only [lower]
  have info := (mem_filter.mp (mem_filter.mp member).1).2
  have above : exp ((21 / 80 : ℝ) * log (N : ℝ)) ≤ (mark : ℝ) :=
    (lt_of_not_ge (mem_filter.mp member).2).le
  have radius := (sprintCentralOrdinarySquareRadius_geometry lengthLower above info.2.2).1
  rw [← sprintTailOrdinarySquareRadius_eq lengthPositive info.1.pos] at radius
  have wheel := sprintCentralOrdinaryWheel_mass (ceiling := exp ((3 / 32) * log (N : ℝ))) radius.le
  have basesBound : ordinaryPilotPruningBases.card ≤ 512 := by
    rw [ordinaryPilotPruningBases_card]
    decide
  have volume := (div_le_div_of_nonneg_right (show (0.73828125 : ℝ) ≤ 0.7403 by norm_num)
    (mul_nonneg (by norm_num) lengthPositive.le)).trans (centralOrdinary_markedVolume_ge_7403 lower)
  exact sprintCentralOrdinaryHighMark_at_volume_level lengthLower member le_rfl (by norm_num)
    (by norm_num) volume ordinaryPilotPruningBases ordinaryPilotPruningBases_prime basesBound wheel
    (by simpa only [show (0.4838 : ℝ) + 0.00001 = 0.48381 by norm_num] using
      centralOrdinary_middleMarkedNormalizer lower upper member)

/-- In the full central interval all physical sieve columns are supplied.
The signed progression estimates and the six integral endpoints are explicit. -/
theorem central_actual_margin_of_signed_AP_and_endpoints [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    {N : ℕ} (even : Even N) (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (initial : log (N : ℝ) ≤ 108 →
      -((centralDistributionPrice (log (N : ℝ)) + 0.00205567) * sieveScale N) ≤
        centralOrdinaryRootAPError N ordinaryPilotPruningBases -
          (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
            centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2)
    (middle : 108 ≤ log (N : ℝ) →
      -(centralDistributionPrice (log (N : ℝ)) * sieveScale N) ≤
        centralOrdinaryRootAPError N ordinaryPilotPruningBases -
          (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
            centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  by_cases before : log (N : ℝ) ≤ 108
  · exact central_actual_margin_initial_of_signed_AP_and_endpoints endpoints even lower before (initial before)
  · have after := (lt_of_not_ge before).le
    exact central_actual_margin_of_signed_AP endpoints even lower upper (middle after)
      (fun _ member => sprintCentralOrdinaryMiddleHigh_GRH after upper member)

#print axioms sprintCentralOrdinaryMiddleHigh_GRH
#print axioms central_actual_margin_of_signed_AP_and_endpoints

end UnifiedSievePilot
