import SprintCentralActualHighClosed
import SprintCentralAPComparison
import SprintGlobal

namespace UnifiedSievePilot

open ChenSections Real

/-- The actual signed progression error in the central ordinary sieve. -/
noncomputable def centralSignedOrdinaryAPError (N : ℕ) : ℝ :=
  centralOrdinaryRootAPError N ordinaryPilotPruningBases -
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
      centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2

theorem central_range_margin_of_AP_envelopes [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    (initial : ∀ {N : ℕ}, Even N → 90 ≤ log (N : ℝ) → log (N : ℝ) ≤ 108 →
      -((0.00908610 + (log (N : ℝ) - 90) / 18 * (0.01217801 - 0.00908610)) * sieveScale N) ≤
        centralSignedOrdinaryAPError N)
    (middle : ∀ {N : ℕ}, Even N → 108 ≤ log (N : ℝ) → log (N : ℝ) ≤ 285 →
      -(1.157 * exp (-0.0007 * (log (N : ℝ) - 108)) / log (N : ℝ) * sieveScale N) ≤
        centralSignedOrdinaryAPError N) : SprintRangeMargin 90 285 := by
  intro N even lower upper
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  apply (central_actual_margin_of_signed_AP_and_endpoints endpoints even lower upper ?_ ?_).1
  · intro before
    have charge := mul_le_mul_of_nonneg_right (centralDistribution_initialChord_le lower before)
      (sieveScale_pos positive).le
    exact (neg_le_neg charge).trans (initial even lower before)
  · intro after
    have charge := mul_le_mul_of_nonneg_right (centralDistribution_dampedLate_le after)
      (sieveScale_pos positive).le
    exact (neg_le_neg charge).trans (middle even after upper)

#print axioms central_range_margin_of_AP_envelopes

end UnifiedSievePilot
