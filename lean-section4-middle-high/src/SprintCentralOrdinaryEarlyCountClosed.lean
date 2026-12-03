import SprintCentralOrdinaryEarlyPhysicalTotal
import SprintCentralOrdinaryEarlyPairDraw

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped Classical BigOperators

noncomputable section

/-- Apply the frozen large marked pair calculation to the entire finite
non-singleton slice at the actual sample. -/
theorem centralEarly_actual_finite [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    (r : ℕ) (member : r ∈ tailLastPrimeFinite) :
    tailDistributionNonSingletonCount N r sample ≤
      centralOrdinaryEarlyDrawCutoff (log (N : ℝ)) r (sample r) *
        centralEarlyPhysicalFinitePrice (log (N : ℝ)) r := by
  apply centralEarly_actual_finite_of_pairs lower upper member sample unit
  have raw := div_le_div_of_nonneg_right
    (centralEarly_markedLargeTriple_average_pointwise lower upper member sample unit)
    (by norm_num : (0 : ℝ) ≤ 2)
  refine raw.trans_eq ?_
  unfold centralEarlyFrozenPairCost centralEarlyPhysicalPairPrice
  ring

theorem centralEarly_total_point_actual [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
    (∑ r ∈ coordinates, tailDistributionAllCount N r sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
      exp (((19 / 40) / 0.9963) * length) * centralEarlySampledTotal coordinates length points := by
  intro length coordinates points sample unit
  exact centralEarly_total_point_le lower upper points unit (centralEarly_actual_finite lower upper sample unit)

theorem centralEarly_total_average_actual [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (old : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256)
    (cross : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185)
    (new : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    Integrable (centralEarlySampledTotal coordinates length) (uniformLabelDraws coordinates) ∧
      (∀ points, 0 ≤ centralEarlySampledTotal coordinates length points) ∧
      224.585 * (∫ points, centralEarlySampledTotal coordinates length points ∂uniformLabelDraws coordinates) ≤
        0.0000092 + centralEarlyRankFiveCharge length + centralEarlyPairEnvelope length +
          0.001171 * centralEarlySingletonDecay length + centralEarlyTailCharge length :=
  centralEarly_total_average lower upper
    (centralEarly_finite_price_nonneg
      (centralEarly_actual_finite lower upper (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)))
    old cross new

#print axioms centralEarly_total_point_actual
#print axioms centralEarly_total_average_actual

end
end UnifiedSievePilot
