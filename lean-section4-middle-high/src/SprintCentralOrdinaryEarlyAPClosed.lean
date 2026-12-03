import SprintCentralOrdinaryEarlyAPCountJoin
import SprintCentralOrdinaryEarlyCountClosed
import SprintCentralOrdinaryEarlyAPAbsolute

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped BigOperators

noncomputable section

/-- The actual early signed ordinary AP estimate, conditional only on the
three exact frozen coefficient totals and the stated GRH hypothesis. -/
theorem centralOrdinaryEarly_signed_of_frozen_totals [GeneralizedRiemannHypothesis]
    (old : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256)
    (cross : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185)
    (new : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007)
    {N : ℕ} (even : Even N) (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    -((0.00908610 + (log (N : ℝ) - 90) / 18 * (0.01217801 - 0.00908610)) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let sampled := centralEarlySampledTotal coordinates length
  obtain ⟨integrable, nonnegative, average⟩ := centralEarly_total_average_actual lower upper old cross new
  refine centralOrdinaryEarly_signed_of_actualCount lower upper sampled integrable nonnegative ?_
    (centralEarly_total_point_actual lower upper) ?_
  · unfold centralEarlyOrdinaryAPEnvelope
    dsimp only [centralEarlySingletonDecay] at average
    linarith only [average]
  · dsimp only
    intro points unit
    simpa only [centralEarlyAPMainRate, centralEarlyAPResidual, centralEarlyUntestedRate, mul_assoc] using
      centralEarlyAPAbsolutePointwise lower upper even points unit

#print axioms centralOrdinaryEarly_signed_of_frozen_totals

end
end UnifiedSievePilot
