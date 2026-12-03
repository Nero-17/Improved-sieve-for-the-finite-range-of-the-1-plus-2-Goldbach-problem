import SprintCentralCertifiedPrincipal
import SprintCentralOrdinaryEarlyAPCertified
import SprintCentralOrdinaryLateAPClosed
import SprintGlobalClosedTail

namespace UnifiedSievePilot

/-- The actual central sieve margin with both distribution estimates and the
six certified first-rejection integral endpoints supplied. -/
theorem sprintCentral_range_margin_closed [ChenSections.GeneralizedRiemannHypothesis] :
    SprintRangeMargin 90 285 :=
  central_range_margin_of_AP_envelopes centralCertifiedRosserEndpoints
    centralOrdinaryEarly_signed_actual centralOrdinary_late_signed_AP

/-- The actual sieve margin from the central cutoff to the upper handoff. -/
theorem sprintRangeMarginFrom90 [ChenSections.GeneralizedRiemannHypothesis] :
    SprintRangeMargin 90 4600 := by
  intro N even lower upper
  by_cases middle : Real.log (N : ℝ) ≤ 285
  · exact sprintCentral_range_margin_closed N even lower middle
  · exact sprintTail_range_margin_closed N even (by linarith [lt_of_not_ge middle]) upper

/-- With the finite low sieve and the binary range supplied, assemble the
paper's representation theorem. -/
theorem sprintGlobalTheorem_of_binary_and_low
    (grh : ChenSections.GeneralizedRiemannHypothesis)
    (binary : BinaryGoldbachUpTo binaryGoldbachLimit)
    (low : SprintRangeMargin 42.83 90)
    {N : ℕ} (atLeastFour : 4 ≤ N) (even : Even N) : PrimeOrDistinctSemiprime N := by
  letI := grh
  exact sprintGlobalTheorem_of_binary_and_lower_ranges grh binary low sprintCentral_range_margin_closed atLeastFour even

#print axioms sprintCentral_range_margin_closed
#print axioms sprintRangeMarginFrom90
#print axioms sprintGlobalTheorem_of_binary_and_low

end UnifiedSievePilot
