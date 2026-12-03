import SprintCentralOrdinaryLateAPIntegral
import SprintCentralOrdinaryLateAPAbsolute

namespace UnifiedSievePilot

open Real ChenSections

/-- The signed progression error for the actual central ordinary sieve in
the late interval, with all physical terminal counts and prices supplied. -/
theorem centralOrdinary_late_signed_AP [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285) :
    -(1.157 * exp (-0.0007 * (log (N : ℝ) - 108)) / log (N : ℝ) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  apply centralOrdinaryLate_signed_of_testedCount lower upper
  intro length coordinates points sample unit
  have physical := centralLateAPAbsolutePointwise lower even points unit
  change centralLateAbsoluteColumns N points ≤ _ at physical
  refine physical.trans_eq ?_
  unfold centralLateAPMainRate centralLateUntestedRate centralOrdinaryLateBaseline
    centralSingletonEffective centralOrdinaryLateEffective length sample coordinates
  ring

#print axioms centralOrdinary_late_signed_AP

end UnifiedSievePilot
