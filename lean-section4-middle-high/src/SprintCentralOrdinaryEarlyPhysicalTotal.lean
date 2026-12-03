import SprintCentralOrdinaryEarlyPhysicalFinite
import SprintCentralOrdinaryEarlyPhysicalSingleton
import SprintCentralOrdinaryEarlyEnvelope
import SprintCentralOrdinarySingletonActualSplit
import SprintTailDistributionMainCount
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped Classical BigOperators

open private tail_finite_weightNonneg from SprintTailDistributionFiniteAverage

noncomputable section

def centralEarlyPhysicalSingletonPrice (length : ℝ) : ℝ :=
  (centralEarlySingleAnchorAt (21 / 80) / 2 + centralEarlySingleAnchorAt (3 / 32) / 2) *
    centralEarlySingletonDecay length

def centralEarlySampledTotal (coordinates : Finset ℕ) (length : ℝ) (points : ↥coordinates → ℝ) : ℝ :=
  (centralEarlySampledFinite coordinates length points + 0.0001455 * centralEarlyPhysicalTailPrice length) +
    centralEarlyPhysicalSingletonPrice length

theorem centralEarly_actual_singleton_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let height := exp (((19 / 40) / 0.9963) * length)
    (∑ r ∈ centralSingletonCoordinates length,
      ((tailDistributionSingletonRootCount N r sample : ℝ) +
        (tailDistributionSingletonMarkCount N r sample : ℝ) / 2) *
          sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
      height * centralEarlyPhysicalSingletonPrice length := by
  intro length height
  let width := centralEarlySingletonWidth length
  let P := centralSingletonPrimeCoefficient width
  have root := (centralSingleton_root_mass_le N sample).trans
    (show exp (3 * (3 / 32) * length) ≤ height *
      ((centralEarlySingleAnchorAt (3 / 32) / 2) * centralEarlySingletonDecay length) by
      have scaled := mul_le_mul_of_nonneg_left (centralEarly_singleton_root_normalized lower)
        (show 0 ≤ height by unfold height; positivity)
      change height * exp ((3 * (3 / 32) - centralEarlySingletonEffective) * length) ≤ _ at scaled
      unfold height at scaled
      rw [← exp_add] at scaled
      unfold centralEarlySingletonEffective at scaled
      convert scaled using 2 <;> congr 1 <;> ring)
  have literal := centralEarly_actual_marked_singleton lower upper sample unit
  have single := mul_le_mul_of_nonneg_left (centralEarly_singleton_marked_normalized lower)
    (show 0 ≤ height by unfold height; positivity)
  change height * (exp (-width) * ((3 / 4) * P * (P + exp (-width)) *
      (exp (-((21 / 80) * length) / 6) + centralSingletonPrimeCoefficient (((21 / 80) * length) / 2)))) ≤ _ at single
  have mark : (∑ r ∈ centralSingletonCoordinates length, (tailDistributionSingletonMarkCount N r sample : ℝ) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) / 2 ≤
      height * ((centralEarlySingleAnchorAt (21 / 80) / 2) * centralEarlySingletonDecay length) := literal.trans (by
    change exp (centralEarlySingletonEffective * length - width) * _ ≤ _
    rw [sub_eq_add_neg, exp_add]
    simpa only [height, centralEarlySingletonEffective, mul_assoc] using single)
  let children := fun last => sprintTailTerminalChildMass (tailLastPrimeChildren last)
  have combine : (∑ r ∈ centralSingletonCoordinates length,
      ((tailDistributionSingletonRootCount N r sample : ℝ) + (tailDistributionSingletonMarkCount N r sample : ℝ) / 2) *
        children r) =
      (∑ r ∈ centralSingletonCoordinates length, (tailDistributionSingletonRootCount N r sample : ℝ) * children r) +
        (∑ r ∈ centralSingletonCoordinates length, (tailDistributionSingletonMarkCount N r sample : ℝ) * children r) / 2 := by
    rw [sum_div, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [combine]
  refine (add_le_add root mark).trans_eq ?_
  unfold centralEarlyPhysicalSingletonPrice
  ring

theorem centralEarly_total_point_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
    (∀ r ∈ tailLastPrimeFinite, tailDistributionNonSingletonCount N r sample ≤
      centralOrdinaryEarlyDrawCutoff length r (sample r) * centralEarlyPhysicalFinitePrice length r) →
    (∑ r ∈ coordinates, tailDistributionAllCount N r sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
      exp (((19 / 40) / 0.9963) * length) * centralEarlySampledTotal coordinates length points := by
  intro length coordinates points sample unit pointwise
  let large := coordinates.filter (251 < ·)
  let cost (r : ℕ) := tailDistributionNonSingletonCount N r sample *
    sprintTailTerminalChildMass (tailLastPrimeChildren r)
  let singleton (r : ℕ) :=
    ((tailDistributionSingletonRootCount N r sample : ℝ) + (tailDistributionSingletonMarkCount N r sample : ℝ) / 2) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)
  have partition : tailLastPrimeFinite ∪ large = coordinates := by
    ext r
    simp only [mem_union, large, mem_filter]
    constructor
    · rintro (small | ⟨member, _⟩)
      · exact centralEarly_finite_last_inside lower upper small
      · exact member
    · intro member
      by_cases high : 251 < r
      · exact Or.inr ⟨member, high⟩
      · have prime := (mem_filter.mp member).2.2
        have above := (mem_filter.mp member).2.1
        have eleven : 11 ≤ r := by by_contra h; interval_cases r <;> norm_num at prime
        exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), eleven, prime⟩)
  have apart : Disjoint tailLastPrimeFinite large := by
    apply disjoint_left.mpr
    intro r before after
    have bounded := mem_range.mp (mem_filter.mp before).1
    have larger := (mem_filter.mp after).2
    omega
  have split (r : ℕ) (_ : r ∈ coordinates) :
      tailDistributionAllCount N r sample * sprintTailTerminalChildMass (tailLastPrimeChildren r) =
        cost r + singleton r := by
    unfold tailDistributionAllCount cost singleton
    rw [centralOrdinary_late_fiber_split_singleton sample]
    unfold tailDistributionNonSingletonCount tailDistributionUnmarkedRank tailDistributionMarkedRank
    norm_num
    ring
  have separated : (∑ r ∈ coordinates, cost r) =
      (∑ r ∈ tailLastPrimeFinite, cost r) + ∑ r ∈ large, cost r := by
    nth_rw 1 [← partition]
    exact sum_union apart
  rw [sum_congr rfl split, sum_add_distrib, separated]
  have before := centralEarly_finite_point_le (N := N) points pointwise
  have after := centralEarly_actual_largeLast_sum lower upper sample unit
  have singles := centralEarly_actual_singleton_le lower upper sample unit
  refine (add_le_add (add_le_add before after) singles).trans_eq ?_
  unfold centralEarlySampledTotal
  ring

theorem centralEarly_singleton_price_nonnegative {length : ℝ} (lower : 90 ≤ length) :
    0 ≤ centralEarlyPhysicalSingletonPrice length := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have mark : 0 ≤ centralEarlySingleAnchorAt (21 / 80) := by
    unfold centralEarlySingleAnchorAt centralEarlyPrimeDensityPrice
    norm_num [centralEarlyTestedSlope]
    positivity
  have root : 0 ≤ centralEarlySingleAnchorAt (3 / 32) := by
    unfold centralEarlySingleAnchorAt centralEarlyPrimeDensityPrice
    norm_num [centralEarlyTestedSlope]
    positivity
  unfold centralEarlyPhysicalSingletonPrice centralEarlySingletonDecay
  positivity

theorem centralEarly_total_nonnegative {coordinates : Finset ℕ} {length : ℝ} (lower : 90 ≤ length)
    (nonnegative : ∀ r ∈ tailLastPrimeFinite, 0 ≤ centralEarlyPhysicalFinitePrice length r)
    (points : ↥coordinates → ℝ) :
    0 ≤ centralEarlySampledTotal coordinates length points := by
  have finite : 0 ≤ centralEarlySampledFinite coordinates length points := by
    unfold centralEarlySampledFinite
    exact sum_nonneg (fun r member =>
      mul_nonneg (nonnegative r member) (mul_nonneg (tail_finite_weightNonneg member) (exp_pos _).le))
  exact add_nonneg (add_nonneg finite (mul_nonneg (by norm_num) (centralEarlyPhysicalTailPrice_nonnegative length)))
    (centralEarly_singleton_price_nonnegative lower)

theorem centralEarly_total_average {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108)
    (nonnegative : ∀ r ∈ tailLastPrimeFinite, 0 ≤ centralEarlyPhysicalFinitePrice length r)
    (old : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256)
    (cross : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185)
    (new : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    Integrable (centralEarlySampledTotal coordinates length) (uniformLabelDraws coordinates) ∧
      (∀ points, 0 ≤ centralEarlySampledTotal coordinates length points) ∧
      224.585 * (∫ points, centralEarlySampledTotal coordinates length points ∂uniformLabelDraws coordinates) ≤
        0.0000092 + centralEarlyRankFiveCharge length + centralEarlyPairEnvelope length +
          0.001171 * centralEarlySingletonDecay length + centralEarlyTailCharge length := by
  intro coordinates
  letI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
  obtain ⟨finiteIntegrable, finiteMean⟩ := centralEarly_finite_average lower upper nonnegative
  change Integrable (centralEarlySampledFinite coordinates length) (uniformLabelDraws coordinates) at finiteIntegrable
  let tail := 0.0001455 * centralEarlyPhysicalTailPrice length
  let singles := centralEarlyPhysicalSingletonPrice length
  have tailIntegrable : Integrable (fun _ : ↥coordinates → ℝ => tail) (uniformLabelDraws coordinates) :=
    integrable_const tail
  have singletonIntegrable : Integrable (fun _ : ↥coordinates → ℝ => singles) (uniformLabelDraws coordinates) :=
    integrable_const singles
  have first : Integrable (fun points => centralEarlySampledFinite coordinates length points + tail)
      (uniformLabelDraws coordinates) := finiteIntegrable.add tailIntegrable
  refine ⟨first.add singletonIntegrable, centralEarly_total_nonnegative lower nonnegative, ?_⟩
  have univ : (uniformLabelDraws coordinates).real Set.univ = 1 := by simp
  change 224.585 * (∫ points, (centralEarlySampledFinite coordinates length points + tail) + singles
    ∂uniformLabelDraws coordinates) ≤ _
  rw [integral_add first singletonIntegrable, integral_add finiteIntegrable tailIntegrable,
    integral_const, integral_const, univ, one_smul, one_smul]
  have finiteBound := (mul_le_mul_of_nonneg_left finiteMean (by norm_num : (0 : ℝ) ≤ 224.585)).trans
    (centralEarly_finite_weighted_envelope lower upper old cross new)
  have tailBound : 224.585 * tail = centralEarlyTailCharge length := by
    unfold tail centralEarlyPhysicalTailPrice centralEarlyTailCharge
    ring
  have singleBound : 224.585 * singles ≤ 0.001171 * centralEarlySingletonDecay length := by
    change 224.585 * centralEarlyPhysicalSingletonPrice length ≤ _
    have point := mul_le_mul_of_nonneg_right centralEarlySingleAnchor_le
      (show 0 ≤ centralEarlySingletonDecay length by unfold centralEarlySingletonDecay; positivity)
    convert point using 1
    unfold centralEarlyPhysicalSingletonPrice centralEarlySingleAnchor
    ring
  rw [mul_add, mul_add, tailBound]
  linarith only [finiteBound, singleBound]

#print axioms centralEarly_total_point_le
#print axioms centralEarly_total_average

end
end UnifiedSievePilot
