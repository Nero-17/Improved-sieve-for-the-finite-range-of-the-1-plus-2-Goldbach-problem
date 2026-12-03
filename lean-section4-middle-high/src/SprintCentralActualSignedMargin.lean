import SprintCentralActualInitialMargin

namespace UnifiedSievePilot

open ChenSections Finset Real

private theorem centralOrdinary_split_AP_costs {N : ℕ} {budget : ℝ}
    (positive : 0 < N)
    (signed : -(budget * sieveScale N) ≤ centralOrdinaryRootAPError N ordinaryPilotPruningBases -
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2) :
    ∃ rootCost markCost : ℝ,
      -(rootCost * sieveScale N) ≤ centralOrdinaryRootAPError N ordinaryPilotPruningBases ∧
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2 ≤ markCost * sieveScale N ∧
      rootCost + markCost ≤ budget := by
  have scalePositive := sieveScale_pos positive
  let rootError := centralOrdinaryRootAPError N ordinaryPilotPruningBases
  let markedError := (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
    centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2
  refine ⟨-rootError / sieveScale N, markedError / sieveScale N, ?_, ?_, ?_⟩
  · change -((-rootError / sieveScale N) * sieveScale N) ≤ rootError
    rw [div_mul_cancel₀ _ scalePositive.ne', neg_neg]
  · change markedError ≤ (markedError / sieveScale N) * sieveScale N
    rw [div_mul_cancel₀ _ scalePositive.ne']
  · rw [← add_div]
    exact (div_le_iff₀ scalePositive).mpr (by
      change -(budget * sieveScale N) ≤ rootError - markedError at signed
      linarith only [signed])

/-- The central comparison consumes the signed AP error directly, preserving
cancellation between the actual root and low-marked errors. -/
theorem central_actual_margin_of_signed_AP [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    {N : ℕ} (even : Even N) (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (signed : -(centralDistributionPrice (log (N : ℝ)) * sieveScale N) ≤
      centralOrdinaryRootAPError N ordinaryPilotPruningBases -
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
          centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2)
    (selberg : ∀ mark ∈ ordinaryPrunedHighMarkIndices N,
        ordinaryPrunedSievedColumn N mark ordinaryPilotPruningBases ≤
          (2 * exp eulerMascheroniConstant * (3 / 32) /
            (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  obtain ⟨_, _, root, marked, combined⟩ := centralOrdinary_split_AP_costs positive signed
  exact central_actual_margin_of_ordinary_distribution endpoints even lower upper root marked selberg combined

theorem central_actual_margin_initial_of_signed_AP [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    {N : ℕ} (even : Even N) (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (signed : -((centralDistributionPrice (log (N : ℝ)) + 0.00205567) * sieveScale N) ≤
      centralOrdinaryRootAPError N ordinaryPilotPruningBases -
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
          centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2)
    (selberg : ∀ mark ∈ ordinaryPrunedHighMarkIndices N,
        ordinaryPrunedSievedColumn N mark ordinaryPilotPruningBases ≤
          (2 * exp eulerMascheroniConstant * (3 / 32) /
            (((mark : ℝ) - 1) * (0.485645 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  obtain ⟨_, _, root, marked, combined⟩ := centralOrdinary_split_AP_costs positive signed
  exact central_actual_margin_initial_of_strong_columns endpoints even lower upper root marked selberg
    (by linarith only [combined])

#print axioms central_actual_margin_of_signed_AP
#print axioms central_actual_margin_initial_of_signed_AP

end UnifiedSievePilot
