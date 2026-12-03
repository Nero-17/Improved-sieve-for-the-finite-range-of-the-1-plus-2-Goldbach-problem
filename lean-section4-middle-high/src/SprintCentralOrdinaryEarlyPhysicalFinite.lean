import SprintCentralOrdinaryEarlyPhysicalRankCounts
import SprintCentralOrdinaryEarlyPhysicalElementary
import SprintCentralOrdinaryEarlyAnchorPrices
import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryLateRankSplit
import SprintTailDistributionLastPrimeData
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections
open scoped Classical BigOperators

open private tail_finite_weightNonneg from SprintTailDistributionFiniteAverage

noncomputable section

def centralEarlyPhysicalPairPrice (length : ℝ) (r : ℕ) : ℝ :=
  centralEarlyFrozenOldPairs r * (90 / length) +
    ((centralEarlyPairIntervals r).map (centralEarlyFrozenCrossBlock r)).sum *
      centralEarlyNewMassEnvelope length / (2 * (centralEarlyFrozenThreshold r : ℝ)) +
    min 1 (exp (centralLastPrimeMaxCharge r : ℝ) / 4603) *
      (centralEarlyNewMassEnvelope length)^2 / (4 * (centralEarlyFrozenThreshold r : ℝ))

def centralEarlyPhysicalFinitePrice (length : ℝ) (r : ℕ) : ℝ :=
  (exp (((-(centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r) / 2) : ℚ) : ℝ) +
    centralEarlyPhysicalElementaryPrice r) +
  (centralEarlyRankFiveDensity r : ℝ) *
    sprintTailCoshRemainder (centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix r : ℝ)) +
  centralEarlyPhysicalPairPrice length r

/-- All finite non-singleton ranks, with the frozen large-mark pair
estimate as the only separate counting input. -/
theorem centralEarly_actual_finite_of_pairs [GeneralizedRiemannHypothesis] {N r : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (member : r ∈ tailLastPrimeFinite) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let tested := centralOrdinaryEarlyDrawCutoff length r (sample r)
    let cutoff := exp (centralEarlyPhysicalMarkThreshold length r)
    (((tailDistributionMarkedTriples N r sample).filter
      (fun entry => cutoff < (entry.1 : ℝ))).card : ℝ) / 2 ≤
      tested * centralEarlyPhysicalPairPrice length r →
    tailDistributionNonSingletonCount N r sample ≤ tested * centralEarlyPhysicalFinitePrice length r := by
  intro length tested cutoff large
  have higher := centralEarly_actual_rankFive lower upper member sample unit
  have elementary := centralEarly_actual_smallRanks lower upper member sample (unit r)
  rw [centralOrdinary_nonSingleton_split sample, centralOrdinary_markedTriple_split sample cutoff]
  unfold centralEarlyPhysicalFinitePrice
  dsimp only at higher elementary
  dsimp only [length, tested, cutoff] at large ⊢
  nlinarith only [higher, elementary, large]

def centralEarlySampledFinite (coordinates : Finset ℕ) (length : ℝ) (points : ↥coordinates → ℝ) : ℝ :=
  ∑ r ∈ tailLastPrimeFinite, centralEarlyPhysicalFinitePrice length r *
    ((tailLastPrimeHarmonicWeight r : ℝ) *
      exp (-((tailLastPrimeLabel r : ℝ) /
        (1 - (centralLastPrimeDensity r : ℝ) * sieveSample coordinates points r))))

theorem centralEarly_finite_point_le {N : ℕ} :
    let length := log (N : ℝ)
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    ∀ points : ↥coordinates → ℝ,
    let sample := sieveSample coordinates points
    (∀ r ∈ tailLastPrimeFinite, tailDistributionNonSingletonCount N r sample ≤
      centralOrdinaryEarlyDrawCutoff length r (sample r) * centralEarlyPhysicalFinitePrice length r) →
    (∑ r ∈ tailLastPrimeFinite, tailDistributionNonSingletonCount N r sample *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
        exp (((19 / 40) / 0.9963) * length) * centralEarlySampledFinite coordinates length points := by
  intro length coordinates points sample pointwise
  unfold centralEarlySampledFinite
  rw [mul_sum]
  apply sum_le_sum
  intro r member
  obtain ⟨_, large, prime⟩ := mem_filter.mp member
  rw [← tail_lastPrimeHarmonicWeight_real prime large]
  refine (mul_le_mul_of_nonneg_right (pointwise r member) (tail_finite_weightNonneg member)).trans_eq ?_
  unfold centralOrdinaryEarlyDrawCutoff sample
  rw [sub_eq_add_neg, exp_add]
  ring

theorem centralEarly_finite_price_nonneg {N : ℕ}
    (available : ∀ r ∈ tailLastPrimeFinite,
      tailDistributionNonSingletonCount N r (fun _ => 0) ≤
        centralOrdinaryEarlyDrawCutoff (log (N : ℝ)) r 0 *
          centralEarlyPhysicalFinitePrice (log (N : ℝ)) r) :
    ∀ r ∈ tailLastPrimeFinite, 0 ≤ centralEarlyPhysicalFinitePrice (log (N : ℝ)) r := by
  intro r member
  have countNonnegative : 0 ≤ tailDistributionNonSingletonCount N r (fun _ => 0) := by
    unfold tailDistributionNonSingletonCount
    positivity
  by_contra! negative
  exact (not_lt_of_ge (countNonnegative.trans (available r member)))
    (mul_neg_of_pos_of_neg (exp_pos _) negative)

theorem centralEarly_finite_average {length : ℝ}
    (lower : 90 ≤ length) (upper : length ≤ 108)
    (nonnegative : ∀ r ∈ tailLastPrimeFinite, 0 ≤ centralEarlyPhysicalFinitePrice length r) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
    Integrable (centralEarlySampledFinite coordinates length) (uniformLabelDraws coordinates) ∧
      (∫ points, centralEarlySampledFinite coordinates length points ∂uniformLabelDraws coordinates) ≤
        ∑ r ∈ tailLastPrimeFinite, centralEarlyPhysicalFinitePrice length r * centralLastPrimeAveragedMass r := by
  exact centralOrdinary_weighted_finite_draw (Subset.rfl)
    (fun _ member => centralEarly_finite_last_inside lower upper member)
    (centralEarlyPhysicalFinitePrice length) nonnegative

theorem centralEarly_finite_weighted_envelope {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108)
    (old : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256)
    (cross : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185)
    (new : (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007) :
    (224.585 : ℝ) *
        (∑ r ∈ tailLastPrimeFinite, centralEarlyPhysicalFinitePrice length r * centralLastPrimeAveragedMass r) ≤
      0.0000092 + centralEarlyRankFiveCharge length + centralEarlyPairEnvelope length := by
  let newMass := centralEarlyNewMassEnvelope length
  have lengthPositive : 0 < length := by linarith only [lower]
  have newNonnegative : 0 ≤ newMass := by
    have nonnegative : 0 ≤ ChenSections.MiddleRevised.reciprocalPrimeMass 4603 (exp ((3 / 32) * length)) := by
      unfold ChenSections.MiddleRevised.reciprocalPrimeMass
      apply sum_nonneg
      intro p hp
      positivity
    exact nonnegative.trans (centralEarly_new_reciprocals_le lower upper)
  have collection :
      (224.585 : ℝ) *
          (∑ r ∈ tailLastPrimeFinite, centralEarlyPhysicalFinitePrice length r * centralLastPrimeAveragedMass r) =
        centralEarlySmallRanks + centralEarlyRankFiveCharge length +
          ((∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) * (90 / length) +
            (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) * newMass +
            (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) * newMass^2) := by
    rw [mul_sum]
    simp only [centralEarlySmallRanks, centralEarlyRankFiveCharge, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    unfold centralEarlyPhysicalFinitePrice centralEarlyPhysicalElementaryPrice centralEarlyPhysicalPairPrice
      centralEarlySmallRanksAtPrime centralEarlyRankFiveChargeAtPrime centralEarlyFrozenWeightedOld
      centralEarlyFrozenWeightedCross centralEarlyFrozenWeightedNew newMass
    ring
  rw [collection]
  unfold centralEarlyPairEnvelope
  exact add_le_add (add_le_add centralEarlySmallRanks_le le_rfl)
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right old (by positivity))
      (mul_le_mul_of_nonneg_right cross newNonnegative)) (mul_le_mul_of_nonneg_right new (sq_nonneg _)))

#print axioms centralEarly_actual_finite_of_pairs
#print axioms centralEarly_finite_average

end
end UnifiedSievePilot
