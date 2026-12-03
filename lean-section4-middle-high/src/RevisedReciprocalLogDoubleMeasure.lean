import RevisedReciprocalLogMeasure
import Mathlib.MeasureTheory.Integral.Prod

namespace ChenSections.SectionFour

open UnifiedSievePilot (sprintTailRadialReciprocalFee)
open MeasureTheory Set Real ChenSections.MiddleRevised

noncomputable section

private theorem integral_integral_sub_le_of_column_discrepancies
    {firstPrime secondPrime firstContinuous secondContinuous : Measure ℝ}
    [IsFiniteMeasure firstPrime] [IsFiniteMeasure secondPrime]
    [IsFiniteMeasure firstContinuous] [IsFiniteMeasure secondContinuous]
    {kernel : ℝ × ℝ → ℝ} {maximumHeight firstError secondError : ℝ}
    (continuousKernel : Continuous kernel) (kernelBounds : ∀ z, kernel z ∈ Icc 0 maximumHeight)
    (first : ∀ y, (∫ x, kernel (x, y) ∂firstPrime) - (∫ x, kernel (x, y) ∂firstContinuous) ≤ firstError)
    (second : ∀ x, (∫ y, kernel (x, y) ∂secondPrime) -
      (∫ y, kernel (x, y) ∂secondContinuous) ≤ secondError) :
    (∫ y, (∫ x, kernel (x, y) ∂firstPrime) ∂secondPrime) -
      (∫ x, (∫ y, kernel (x, y) ∂secondContinuous) ∂firstContinuous) ≤
        firstError * secondPrime.real univ + secondError * firstContinuous.real univ := by
  have productIntegrable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable kernel (μ.prod ν) :=
    Integrable.of_mem_Icc 0 maximumHeight continuousKernel.measurable.aemeasurable
      (Filter.Eventually.of_forall kernelBounds)
  have firstPrimeOuter : Integrable (fun y => ∫ x, kernel (x, y) ∂firstPrime) secondPrime :=
    (productIntegrable firstPrime secondPrime).integral_prod_right
  have firstContinuousOuter : Integrable (fun y => ∫ x, kernel (x, y) ∂firstContinuous) secondPrime :=
    (productIntegrable firstContinuous secondPrime).integral_prod_right
  have secondPrimeOuter : Integrable (fun x => ∫ y, kernel (x, y) ∂secondPrime) firstContinuous :=
    (productIntegrable firstContinuous secondPrime).integral_prod_left
  have secondContinuousOuter :
      Integrable (fun x => ∫ y, kernel (x, y) ∂secondContinuous) firstContinuous :=
    (productIntegrable firstContinuous secondContinuous).integral_prod_left
  have firstComparison := integral_mono (firstPrimeOuter.sub firstContinuousOuter)
    (integrable_const firstError) first
  simp only [Pi.sub_apply] at firstComparison
  rw [integral_sub firstPrimeOuter firstContinuousOuter, integral_const, smul_eq_mul]
    at firstComparison
  have secondComparison := integral_mono (secondPrimeOuter.sub secondContinuousOuter)
    (integrable_const secondError) second
  simp only [Pi.sub_apply] at secondComparison
  rw [integral_sub secondPrimeOuter secondContinuousOuter, integral_const, smul_eq_mul]
    at secondComparison
  have interchange := integral_integral_swap (f := fun x y => kernel (x, y))
    (productIntegrable firstContinuous secondPrime)
  rw [← interchange] at firstComparison
  rw [mul_comm firstError, mul_comm secondError]
  linarith only [firstComparison, secondComparison]

/-- The two quartic-column replacements carry the second prime mass and the first
continuous mass, respectively. The mixed sum and integral interchange by Fubini. -/
theorem revisedLongQuarticDoublePrimeColumn_sub_integral_le_mass [GeneralizedRiemannHypothesis]
    {length center threshold firstLower firstUpper secondLower secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (thresholdBound : 26 ≤ threshold)
    (firstAbove : threshold ≤ firstLower) (secondAbove : threshold ≤ secondLower)
    (firstOrder : firstLower ≤ firstUpper) (secondOrder : secondLower ≤ secondUpper) :
    (∑ secondPrime ∈ (Finset.Ioc ⌊exp secondLower⌋₊ ⌊exp secondUpper⌋₊).filter Nat.Prime,
      (∑ firstPrime ∈ (Finset.Ioc ⌊exp firstLower⌋₊ ⌊exp firstUpper⌋₊).filter Nat.Prime,
        longColumnQuarticWeight length (center - log (secondPrime : ℝ)) (log (firstPrime : ℝ)) /
          (firstPrime : ℝ)) / (secondPrime : ℝ)) -
      (∫ x in firstLower..firstUpper,
        (∫ y in secondLower..secondUpper, longColumnQuarticWeight length (center - y) x / y) / x) ≤
      (4 / 27) * sprintTailRadialReciprocalFee threshold *
        (reciprocalPrimeMass (exp secondLower) (exp secondUpper) + (log firstUpper - log firstLower)) := by
  have firstPositive : 0 < firstLower := by linarith
  have secondPositive : 0 < secondLower := by linarith
  let firstPrime := (longPrimeLogMeasure firstUpper).restrict (Ioc firstLower firstUpper)
  let secondPrime := (longPrimeLogMeasure secondUpper).restrict (Ioc secondLower secondUpper)
  let firstContinuous := longColumnReciprocalMeasure.restrict (Ioc firstLower firstUpper)
  let secondContinuous := longColumnReciprocalMeasure.restrict (Ioc secondLower secondUpper)
  let : IsFiniteMeasure firstPrime :=
    isFiniteMeasure_restrict.mpr (longColumnAtomicMeasure_ne_top _ _ _ _)
  let : IsFiniteMeasure secondPrime :=
    isFiniteMeasure_restrict.mpr (longColumnAtomicMeasure_ne_top _ _ _ _)
  let : IsFiniteMeasure firstContinuous := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (longColumnReciprocalMeasure_Icc_ne_top firstPositive)
      (measure_mono Ioc_subset_Icc_self))
  let : IsFiniteMeasure secondContinuous := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (longColumnReciprocalMeasure_Icc_ne_top secondPositive)
      (measure_mono Ioc_subset_Icc_self))
  let kernel (z : ℝ × ℝ) := longColumnQuarticWeight length (center - z.2) z.1
  have kernelContinuous : Continuous kernel := by
    unfold kernel longColumnQuarticWeight quarticRadialDensity
    fun_prop
  have kernelSwap (x y : ℝ) : kernel (x, y) = longColumnQuarticWeight length (center - x) y := by
    change quarticRadialDensity length (max 0 (center - y - x)) =
      quarticRadialDensity length (max 0 (center - x - y))
    rw [show center - y - x = center - x - y by ring]
  have firstSlice (y : ℝ) : (∫ x, kernel (x, y) ∂firstPrime) -
      (∫ x, kernel (x, y) ∂firstContinuous) ≤ (4 / 27) * sprintTailRadialReciprocalFee threshold := by
    change (∫ x in Ioc firstLower firstUpper, longColumnQuarticWeight length (center - y) x
        ∂longPrimeLogMeasure firstUpper) -
      (∫ x in Ioc firstLower firstUpper, longColumnQuarticWeight length (center - y) x
        ∂longColumnReciprocalMeasure) ≤ _
    rw [integral_longPrimeLogMeasure_Ioc, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => firstPositive.trans member.1), ← intervalIntegral.integral_of_le firstOrder]
    exact revisedLongQuarticPrimeColumn_sub_integral_le lengthLarge thresholdBound firstAbove firstOrder
  have secondSlice (x : ℝ) : (∫ y, kernel (x, y) ∂secondPrime) -
      (∫ y, kernel (x, y) ∂secondContinuous) ≤ (4 / 27) * sprintTailRadialReciprocalFee threshold := by
    simp_rw [kernelSwap]
    change (∫ y in Ioc secondLower secondUpper, longColumnQuarticWeight length (center - x) y
        ∂longPrimeLogMeasure secondUpper) -
      (∫ y in Ioc secondLower secondUpper, longColumnQuarticWeight length (center - x) y
        ∂longColumnReciprocalMeasure) ≤ _
    rw [integral_longPrimeLogMeasure_Ioc, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => secondPositive.trans member.1), ← intervalIntegral.integral_of_le secondOrder]
    exact revisedLongQuarticPrimeColumn_sub_integral_le lengthLarge thresholdBound secondAbove secondOrder
  have comparison := integral_integral_sub_le_of_column_discrepancies kernelContinuous
    (fun z => longColumnQuarticWeight_bounds lengthLarge z.1) firstSlice secondSlice
  have primeMass : secondPrime.real univ = reciprocalPrimeMass (exp secondLower) (exp secondUpper) := by
    change ((longPrimeLogMeasure secondUpper).restrict (Ioc secondLower secondUpper)).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, longPrimeLogMeasure_real_Ioc le_rfl]
  have continuousMass : firstContinuous.real univ = log firstUpper - log firstLower := by
    change (longColumnReciprocalMeasure.restrict (Ioc firstLower firstUpper)).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      longColumnReciprocalMeasure_real_Ioc firstPositive firstOrder]
  rw [primeMass, continuousMass, ← mul_add] at comparison
  dsimp only [kernel, firstPrime, secondPrime, firstContinuous, secondContinuous] at comparison
  rw [integral_longPrimeLogMeasure_Ioc (lower := secondLower) (upper := secondUpper),
    integral_longColumnReciprocalMeasure _ (range := Ioc firstLower firstUpper) measurableSet_Ioc
      (fun _ member => firstPositive.trans member.1), ← intervalIntegral.integral_of_le firstOrder]
    at comparison
  simp_rw [integral_longPrimeLogMeasure_Ioc,
    integral_longColumnReciprocalMeasure _ (range := Ioc secondLower secondUpper) measurableSet_Ioc
      (fun _ member => secondPositive.trans member.1), ← intervalIntegral.integral_of_le secondOrder]
    at comparison
  exact comparison


#print axioms revisedLongQuarticDoublePrimeColumn_sub_integral_le_mass

end

end ChenSections.SectionFour
