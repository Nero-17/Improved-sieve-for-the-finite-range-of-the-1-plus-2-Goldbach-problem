import SprintBinary
import SprintGlobal
import SprintHandoff4600

namespace UnifiedSievePilot

/-- The manuscript's direct handoff uses the companion half-line proof, with
the published binary check supplied at its exact finite cutoff. -/
theorem sprintGlobalTheorem_of_binary_and_range
    (grh : ChenSections.GeneralizedRiemannHypothesis)
    (binary : BinaryGoldbachUpTo binaryGoldbachLimit)
    (low : SprintRangeMargin 42.83 90)
    (middle : SprintRangeMargin 90 285)
    (upper : SprintRangeMargin 280 4600)
    {N : ℕ} (atLeastFour : 4 ≤ N) (even : Even N) :
    PrimeOrDistinctSemiprime N := by
  have cutoff : binaryGoldbachLimit = 4000000000000000000 := by decide
  exact sprintGlobalTheorem
    (fun n nEven nLower nUpper => binary n nLower (by rwa [cutoff]) nEven)
    low middle upper (representation_of_log_ge_4600 grh) atLeastFour even

#print axioms sprintGlobalTheorem_of_binary_and_range

end UnifiedSievePilot
