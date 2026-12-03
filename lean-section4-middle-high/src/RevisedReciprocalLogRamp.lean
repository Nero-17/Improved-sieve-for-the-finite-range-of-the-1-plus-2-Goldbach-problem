import RevisedReciprocalLogDoubleMeasure
import ChenSections.MiddleRevisedLongRamp

namespace ChenSections.SectionFour

open UnifiedSievePilot (sprintTailRadialReciprocalFee)
open MeasureTheory Set Real ChenSections.MiddleRevised
open scoped Classical

noncomputable section

private def longColumnPrimes (lower upper : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime

private def longQuarticPrimePairWeight (length center : ℝ) (first second : ℕ) : ℝ :=
  longColumnQuarticWeight length (center - log (second : ℝ)) (log (first : ℝ)) /
    (first : ℝ) / (second : ℝ)

private def strictGate (gate position : ℝ) : ℝ := if gate < position then 1 else 0

private theorem strictGate_measurable (position : ℝ) : Measurable (fun gate => strictGate gate position) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem longColumnPrimes_filter_eq {lower gate upper : ℝ} (above : lower ≤ gate) :
    (longColumnPrimes lower upper).filter (fun prime : ℕ => gate < log (prime : ℝ)) =
      longColumnPrimes gate upper := by
  ext prime
  by_cases isPrime : prime.Prime
  · have primePositive : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    simp only [longColumnPrimes, Finset.mem_filter, isPrime, and_true, Finset.mem_Ioc,
      Nat.floor_lt (exp_pos lower).le, Nat.floor_lt (exp_pos gate).le, lt_log_iff_exp_lt primePositive]
    constructor
    · exact fun member => ⟨member.2, member.1.2⟩
    · exact fun member => ⟨⟨(exp_le_exp.mpr above).trans_lt member.1, member.2⟩, member.1⟩
  · simp [longColumnPrimes, isPrime]

private theorem reciprocalPrimeMass_log_mono_lower {lower gate upper : ℝ} (above : lower ≤ gate) :
    reciprocalPrimeMass (exp gate) (exp upper) ≤ reciprocalPrimeMass (exp lower) (exp upper) := by
  change (∑ prime ∈ longColumnPrimes gate upper, 1 / (prime : ℝ)) ≤
    ∑ prime ∈ longColumnPrimes lower upper, 1 / (prime : ℝ)
  rw [← longColumnPrimes_filter_eq above]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

/-- The double reciprocal-prime sum with both linear lower ramps. -/
def longQuarticRampedPrimeColumns
    (length center firstLower firstSharp firstUpper secondLower secondSharp secondUpper : ℝ) : ℝ :=
  ∑ second ∈ longColumnPrimes secondLower secondUpper,
    ∑ first ∈ longColumnPrimes firstLower firstUpper,
      longQuarticPrimePairWeight length center first second *
        longColumnLowerRamp firstLower firstSharp (log (first : ℝ)) *
        longColumnLowerRamp secondLower secondSharp (log (second : ℝ))

/-- The double reciprocal-prime sum for sharp gates and fixed upper caps. -/
def longQuarticSharpPrimeColumns (length center firstGate firstUpper secondGate secondUpper : ℝ) : ℝ :=
  ∑ second ∈ longColumnPrimes secondGate secondUpper,
    ∑ first ∈ longColumnPrimes firstGate firstUpper, longQuarticPrimePairWeight length center first second

theorem longQuarticSharpPrimeColumns_sub_integral_le_mass [GeneralizedRiemannHypothesis]
    {length center threshold firstGate firstUpper secondGate secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (thresholdBound : 26 ≤ threshold)
    (firstAbove : threshold ≤ firstGate) (secondAbove : threshold ≤ secondGate)
    (firstOrder : firstGate ≤ firstUpper) (secondOrder : secondGate ≤ secondUpper) :
    longQuarticSharpPrimeColumns length center firstGate firstUpper secondGate secondUpper -
      longQuarticContinuousColumns length center firstGate firstUpper secondGate secondUpper ≤
      (4 / 27) * sprintTailRadialReciprocalFee threshold *
        (reciprocalPrimeMass (exp secondGate) (exp secondUpper) + (log firstUpper - log firstGate)) := by
  simpa only [longQuarticSharpPrimeColumns, longColumnPrimes, longQuarticPrimePairWeight,
    longQuarticContinuousColumns, Finset.sum_div] using
    revisedLongQuarticDoublePrimeColumn_sub_integral_le_mass (center := center) lengthLarge
      thresholdBound firstAbove secondAbove firstOrder secondOrder

/-- Lebesgue measure on the rectangle of the two sharp-gate parameters. -/
def longGatePairMeasure (firstLower firstSharp secondLower secondSharp : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc firstLower firstSharp)).prod (volume.restrict (Ioc secondLower secondSharp))

instance (firstLower firstSharp secondLower secondSharp : ℝ) :
    IsFiniteMeasure (longGatePairMeasure firstLower firstSharp secondLower secondSharp) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc firstLower firstSharp)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc secondLower secondSharp)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  unfold longGatePairMeasure
  infer_instance

/-- The actual ramped finite sum is the normalized integral of its sharp-gate sums. -/
theorem longQuarticRampedPrimeColumns_gateAverage
    {length center firstLower firstSharp firstUpper secondLower secondSharp secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (firstRamp : firstLower < firstSharp)
    (secondRamp : secondLower < secondSharp) :
    Integrable (fun z : ℝ × ℝ => longQuarticSharpPrimeColumns length center z.1 firstUpper z.2 secondUpper)
        (longGatePairMeasure firstLower firstSharp secondLower secondSharp) ∧
      (∫ z : ℝ × ℝ, longQuarticSharpPrimeColumns length center z.1 firstUpper z.2 secondUpper
          ∂longGatePairMeasure firstLower firstSharp secondLower secondSharp) /
          ((firstSharp - firstLower) * (secondSharp - secondLower)) =
        longQuarticRampedPrimeColumns length center firstLower firstSharp firstUpper
          secondLower secondSharp secondUpper := by
  have firstWidthPositive := sub_pos.mpr firstRamp
  have secondWidthPositive := sub_pos.mpr secondRamp
  let firstMeasure := (volume : Measure ℝ).restrict (Ioc firstLower firstSharp)
  let secondMeasure := (volume : Measure ℝ).restrict (Ioc secondLower secondSharp)
  let : IsFiniteMeasure firstMeasure := isFiniteMeasure_restrict.mpr (by simp)
  let : IsFiniteMeasure secondMeasure := isFiniteMeasure_restrict.mpr (by simp)
  let gateTerm (first second : ℕ) (z : ℝ × ℝ) :=
    longQuarticPrimePairWeight length center first second * strictGate z.1 (log (first : ℝ)) *
      strictGate z.2 (log (second : ℝ))
  let sharpSums (z : ℝ × ℝ) := ∑ second ∈ longColumnPrimes secondLower secondUpper,
    ∑ first ∈ longColumnPrimes firstLower firstUpper, gateTerm first second z
  have termIntegrable (first second : ℕ) :
      Integrable (gateTerm first second) (firstMeasure.prod secondMeasure) := by
    have measurableTerm : Measurable (gateTerm first second) :=
      (measurable_const.mul ((strictGate_measurable _).comp measurable_fst)).mul
        ((strictGate_measurable _).comp measurable_snd)
    have coefficientNonnegative : 0 ≤ longQuarticPrimePairWeight length center first second := by
      unfold longQuarticPrimePairWeight
      exact div_nonneg (div_nonneg (longColumnQuarticWeight_bounds lengthLarge _).1 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    apply Integrable.of_mem_Icc 0 (longQuarticPrimePairWeight length center first second)
      measurableTerm.aemeasurable
    exact Filter.Eventually.of_forall fun z => by
      unfold gateTerm strictGate
      split_ifs <;> simp [coefficientNonnegative]
  have sharpSumsIntegrable : Integrable sharpSums (firstMeasure.prod secondMeasure) := by
    unfold sharpSums
    exact integrable_finsetSum _ fun second _ => integrable_finsetSum _ fun first _ =>
      termIntegrable first second
  have termAverage (first second : ℕ) :
      (∫ z, gateTerm first second z ∂firstMeasure.prod secondMeasure) /
          ((firstSharp - firstLower) * (secondSharp - secondLower)) =
        longQuarticPrimePairWeight length center first second *
          longColumnLowerRamp firstLower firstSharp (log (first : ℝ)) *
          longColumnLowerRamp secondLower secondSharp (log (second : ℝ)) := by
    rw [integral_prod _ (termIntegrable first second)]
    have inner (gate : ℝ) :
        (∫ u, gateTerm first second (gate, u) ∂secondMeasure) =
          (longQuarticPrimePairWeight length center first second * strictGate gate (log (first : ℝ))) *
            (∫ u, strictGate u (log (second : ℝ)) ∂secondMeasure) := by
      exact integral_const_mul (μ := secondMeasure)
        (longQuarticPrimePairWeight length center first second * strictGate gate (log (first : ℝ)))
        (fun u => strictGate u (log (second : ℝ)))
    simp_rw [inner]
    rw [integral_mul_const, integral_const_mul,
      longColumnLowerRamp_eq_gate_average firstRamp, longColumnLowerRamp_eq_gate_average secondRamp]
    simp only [firstMeasure, secondMeasure, intervalIntegral.integral_of_le firstRamp.le,
      intervalIntegral.integral_of_le secondRamp.le, strictGate]
    field_simp [firstWidthPositive.ne', secondWidthPositive.ne']
  have sharpSumsAverage :
      (∫ z, sharpSums z ∂firstMeasure.prod secondMeasure) /
          ((firstSharp - firstLower) * (secondSharp - secondLower)) =
        longQuarticRampedPrimeColumns length center firstLower firstSharp firstUpper
          secondLower secondSharp secondUpper := by
    unfold sharpSums longQuarticRampedPrimeColumns
    rw [integral_finsetSum _ (fun second _ => integrable_finsetSum _ fun first _ =>
      termIntegrable first second), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro second _
    rw [integral_finsetSum _ (fun first _ => termIntegrable first second), Finset.sum_div]
    apply Finset.sum_congr rfl
    exact fun first _ => termAverage first second
  have support : ∀ᵐ z ∂firstMeasure.prod secondMeasure,
      z ∈ Ioc firstLower firstSharp ×ˢ Ioc secondLower secondSharp := by
    dsimp only [firstMeasure, secondMeasure]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have sharpSums_eq (z : ℝ × ℝ) (firstIn : z.1 ∈ Ioc firstLower firstSharp)
      (secondIn : z.2 ∈ Ioc secondLower secondSharp) :
      sharpSums z = ∑ second ∈ longColumnPrimes z.2 secondUpper,
        ∑ first ∈ longColumnPrimes z.1 firstUpper, longQuarticPrimePairWeight length center first second := by
    rw [← longColumnPrimes_filter_eq firstIn.1.le, ← longColumnPrimes_filter_eq secondIn.1.le]
    unfold sharpSums
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro second _
    by_cases accepted : z.2 < log (second : ℝ)
    · simp only [gateTerm, strictGate, accepted, ite_eq_left, mul_one, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro first _
      by_cases acceptedFirst : z.1 < log (first : ℝ) <;> simp [acceptedFirst]
    · simp [gateTerm, strictGate, accepted]
  have agreement : sharpSums =ᵐ[firstMeasure.prod secondMeasure]
      (fun z => longQuarticSharpPrimeColumns length center z.1 firstUpper z.2 secondUpper) :=
    support.mono fun z member => sharpSums_eq z member.1 member.2
  refine ⟨sharpSumsIntegrable.congr agreement, ?_⟩
  unfold longGatePairMeasure
  rwa [← integral_congr_ae agreement]

#print axioms longQuarticRampedPrimeColumns_gateAverage

end

end ChenSections.SectionFour
