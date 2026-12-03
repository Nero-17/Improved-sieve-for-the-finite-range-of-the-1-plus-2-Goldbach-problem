import ChenSections.MiddleRevisedLongKernelShape
import Mathlib.MeasureTheory.Integral.Prod
import ChenSections.MiddleRevisedLongMeasures

namespace UnifiedSievePilot

open MeasureTheory Set Real ChenSections.MiddleRevised
open scoped Classical NNReal

noncomputable section

/-- Half-open and closed reciprocal-prime interval masses. -/
def pilotLongReciprocalMass (left right : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, 1 / (q : ℝ)

def pilotLongReciprocalMassClosed (left right : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc ⌈left⌉₊ ⌊right⌋₊).filter Nat.Prime, 1 / (q : ℝ)

private def longPrimeIndices (upper : ℝ) : Finset ℕ :=
  (Finset.range (⌊exp upper⌋₊ + 1)).filter Nat.Prime

/-- Reciprocal prime atoms in the logarithmic coordinate up to the stated upper cutoff. -/
def longPrimeLogMeasure (upper : ℝ) : Measure ℝ :=
  longColumnAtomicMeasure (longPrimeIndices upper) (fun prime => log (prime : ℝ))
    (fun prime => (prime : ℝ≥0)⁻¹)

private theorem longPrimeIndices_filter_Ioc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (longPrimeIndices upper).filter (fun prime : ℕ => log (prime : ℝ) ∈ Ioc left right) =
      (Finset.Ioc ⌊exp left⌋₊ ⌊exp right⌋₊).filter Nat.Prime := by
  have expRightBelow : exp right ≤ exp upper := exp_le_exp.mpr rightBelow
  ext prime
  by_cases isPrime : prime.Prime
  · have primePositive : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    simp only [longPrimeIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      isPrime, and_true, mem_Ioc, Finset.mem_Ioc, Nat.floor_lt (exp_pos left).le,
      Nat.le_floor_iff (exp_pos right).le, Nat.le_floor_iff (exp_pos upper).le,
      lt_log_iff_exp_lt primePositive, log_le_iff_le_exp primePositive]
    exact and_iff_right_of_imp (fun member => member.2.trans expRightBelow)
  · simp [longPrimeIndices, isPrime]

private theorem longPrimeIndices_filter_Icc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (longPrimeIndices upper).filter (fun prime : ℕ => log (prime : ℝ) ∈ Icc left right) =
      (Finset.Icc ⌈exp left⌉₊ ⌊exp right⌋₊).filter Nat.Prime := by
  have expRightBelow : exp right ≤ exp upper := exp_le_exp.mpr rightBelow
  ext prime
  by_cases isPrime : prime.Prime
  · have primePositive : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    simp only [longPrimeIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      isPrime, and_true, mem_Icc, Finset.mem_Icc, Nat.ceil_le,
      Nat.le_floor_iff (exp_pos right).le, Nat.le_floor_iff (exp_pos upper).le,
      le_log_iff_exp_le primePositive, log_le_iff_le_exp primePositive]
    exact and_iff_right_of_imp (fun member => member.2.trans expRightBelow)
  · simp [longPrimeIndices, isPrime]

theorem longPrimeLogMeasure_real_Ioc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (longPrimeLogMeasure upper).real (Ioc left right) = pilotLongReciprocalMass (exp left) (exp right) := by
  rw [longPrimeLogMeasure, longColumnAtomicMeasure_real, pilotLongReciprocalMass]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Ioc (left := left) rightBelow) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, one_div]

theorem longPrimeLogMeasure_real_Icc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (longPrimeLogMeasure upper).real (Icc left right) =
      pilotLongReciprocalMassClosed (exp left) (exp right) := by
  rw [longPrimeLogMeasure, longColumnAtomicMeasure_real, pilotLongReciprocalMassClosed]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Icc (left := left) rightBelow) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, one_div]

theorem integral_longPrimeLogMeasure_Ioc (weight : ℝ → ℝ) {lower upper : ℝ} :
    (∫ u in Ioc lower upper, weight u ∂longPrimeLogMeasure upper) =
      ∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
        weight (log (prime : ℝ)) / (prime : ℝ) := by
  rw [longPrimeLogMeasure, integral_longColumnAtomicMeasure _ _ _ _ measurableSet_Ioc]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Ioc (left := lower) (right := upper) le_rfl) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv, mul_comm]

/-- Replace a single gated prime column using the two reciprocal-mass tests. -/
theorem longPrimeColumn_sub_integral_le_of_log_discrepancy
    {weight : ℝ → ℝ} {lower upper maximumHeight intervalError : ℝ}
    (lowerPositive : 0 < lower) (ordered : lower ≤ upper)
    (continuousWeight : Continuous weight)
    (maximumHeight_nonneg : 0 ≤ maximumHeight) (intervalError_nonneg : 0 ≤ intervalError)
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ weight u)
    (bounded : ∀ u ∈ Icc lower upper, weight u ≤ maximumHeight)
    (levelOrderConnected : ∀ height ∈ Ioc 0 maximumHeight,
      OrdConnected ({u | height ≤ weight u} ∩ Icc lower upper))
    (closedIntervalDiscrepancy : ∀ {left right}, lower < left → left ≤ right → right ≤ upper →
      pilotLongReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + intervalError)
    (halfOpenIntervalDiscrepancy : ∀ {right}, lower ≤ right → right ≤ upper →
      pilotLongReciprocalMass (exp lower) (exp right) ≤ log right - log lower + intervalError) :
    (∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
      weight (log (prime : ℝ)) / (prime : ℝ)) -
      (∫ u in lower..upper, weight u / u) ≤ maximumHeight * intervalError := by
  have atomicFinite : longPrimeLogMeasure upper (Ioc lower upper) ≠ ⊤ :=
    longColumnAtomicMeasure_ne_top _ _ _ _
  have reciprocalFinite : longColumnReciprocalMeasure (Ioc lower upper) ≠ ⊤ :=
    ne_top_of_le_ne_top (longColumnReciprocalMeasure_Icc_ne_top lowerPositive)
      (measure_mono Ioc_subset_Icc_self)
  have comparison := integral_Ioc_sub_le_of_interval_discrepancy atomicFinite reciprocalFinite
    continuousWeight maximumHeight_nonneg intervalError_nonneg nonnegative bounded levelOrderConnected
    (fun {left right} leftAbove endpoints rightBelow => by
      rw [longPrimeLogMeasure_real_Icc rightBelow,
        longColumnReciprocalMeasure_real_Icc (lowerPositive.trans leftAbove) endpoints]
      exact closedIntervalDiscrepancy leftAbove endpoints rightBelow)
    (fun {right} endpoints rightBelow => by
      rw [longPrimeLogMeasure_real_Ioc rightBelow,
        longColumnReciprocalMeasure_real_Ioc lowerPositive endpoints]
      exact halfOpenIntervalDiscrepancy endpoints rightBelow)
  rwa [integral_longPrimeLogMeasure_Ioc,
    integral_longColumnReciprocalMeasure weight measurableSet_Ioc
      (fun _ member => lowerPositive.trans member.1), ← intervalIntegral.integral_of_le ordered]
    at comparison


theorem pilotLong_integral_integral_sub_le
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



theorem pilotLongQuarticDoublePrimeColumn_sub_integral_le
    {length center firstLower firstUpper secondLower secondUpper firstError secondError : ℝ}
    (lengthLarge : 25 / 12 < length)
    (firstPositive : 0 < firstLower) (secondPositive : 0 < secondLower)
    (firstErrorNonnegative : 0 ≤ firstError) (secondErrorNonnegative : 0 ≤ secondError)
    (firstClosed : ∀ {left right}, firstLower < left → left ≤ right → right ≤ firstUpper →
      pilotLongReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + firstError)
    (firstOpen : ∀ {right}, firstLower ≤ right → right ≤ firstUpper →
      pilotLongReciprocalMass (exp firstLower) (exp right) ≤ log right - log firstLower + firstError)
    (secondClosed : ∀ {left right}, secondLower < left → left ≤ right → right ≤ secondUpper →
      pilotLongReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + secondError)
    (secondOpen : ∀ {right}, secondLower ≤ right → right ≤ secondUpper →
      pilotLongReciprocalMass (exp secondLower) (exp right) ≤ log right - log secondLower + secondError)
    (firstOrder : firstLower ≤ firstUpper) (secondOrder : secondLower ≤ secondUpper) :
    (∑ secondPrime ∈ (Finset.Ioc ⌊exp secondLower⌋₊ ⌊exp secondUpper⌋₊).filter Nat.Prime,
      (∑ firstPrime ∈ (Finset.Ioc ⌊exp firstLower⌋₊ ⌊exp firstUpper⌋₊).filter Nat.Prime,
        longColumnQuarticWeight length (center - log (secondPrime : ℝ)) (log (firstPrime : ℝ)) /
          (firstPrime : ℝ)) / (secondPrime : ℝ)) -
      (∫ x in firstLower..firstUpper,
        (∫ y in secondLower..secondUpper, longColumnQuarticWeight length (center - y) x / y) / x) ≤
      (4 / 27) * (firstError * pilotLongReciprocalMass (exp secondLower) (exp secondUpper) +
        secondError * (log firstUpper - log firstLower)) := by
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
      (∫ x, kernel (x, y) ∂firstContinuous) ≤ (4 / 27) * firstError := by
    change (∫ x in Ioc firstLower firstUpper, longColumnQuarticWeight length (center - y) x
        ∂longPrimeLogMeasure firstUpper) -
      (∫ x in Ioc firstLower firstUpper, longColumnQuarticWeight length (center - y) x
        ∂longColumnReciprocalMeasure) ≤ _
    rw [integral_longPrimeLogMeasure_Ioc, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => firstPositive.trans member.1), ← intervalIntegral.integral_of_le firstOrder]
    apply longPrimeColumn_sub_integral_le_of_log_discrepancy firstPositive firstOrder
      (longColumnQuarticWeight_continuous length _) (by norm_num) firstErrorNonnegative
      (fun u _ => (longColumnQuarticWeight_bounds lengthLarge u).1)
      (fun u _ => (longColumnQuarticWeight_bounds lengthLarge u).2) _ firstClosed firstOpen
    exact fun _ member => (longColumnQuarticWeight_level_ordConnected lengthLarge member.1).inter inferInstance
  have secondSlice (x : ℝ) : (∫ y, kernel (x, y) ∂secondPrime) -
      (∫ y, kernel (x, y) ∂secondContinuous) ≤ (4 / 27) * secondError := by
    simp_rw [kernelSwap]
    change (∫ y in Ioc secondLower secondUpper, longColumnQuarticWeight length (center - x) y
        ∂longPrimeLogMeasure secondUpper) -
      (∫ y in Ioc secondLower secondUpper, longColumnQuarticWeight length (center - x) y
        ∂longColumnReciprocalMeasure) ≤ _
    rw [integral_longPrimeLogMeasure_Ioc, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => secondPositive.trans member.1), ← intervalIntegral.integral_of_le secondOrder]
    apply longPrimeColumn_sub_integral_le_of_log_discrepancy secondPositive secondOrder
      (longColumnQuarticWeight_continuous length _) (by norm_num) secondErrorNonnegative
      (fun u _ => (longColumnQuarticWeight_bounds lengthLarge u).1)
      (fun u _ => (longColumnQuarticWeight_bounds lengthLarge u).2) _ secondClosed secondOpen
    exact fun _ member => (longColumnQuarticWeight_level_ordConnected lengthLarge member.1).inter inferInstance
  have comparison := pilotLong_integral_integral_sub_le kernelContinuous
    (fun z => longColumnQuarticWeight_bounds lengthLarge z.1) firstSlice secondSlice
  have primeMass : secondPrime.real univ = pilotLongReciprocalMass (exp secondLower) (exp secondUpper) := by
    change ((longPrimeLogMeasure secondUpper).restrict (Ioc secondLower secondUpper)).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, longPrimeLogMeasure_real_Ioc le_rfl]
  have continuousMass : firstContinuous.real univ = log firstUpper - log firstLower := by
    change (longColumnReciprocalMeasure.restrict (Ioc firstLower firstUpper)).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      longColumnReciprocalMeasure_real_Ioc firstPositive firstOrder]
  rw [primeMass, continuousMass] at comparison
  dsimp only [kernel, firstPrime, secondPrime, firstContinuous, secondContinuous] at comparison
  rw [integral_longPrimeLogMeasure_Ioc (lower := secondLower) (upper := secondUpper),
    integral_longColumnReciprocalMeasure _ (range := Ioc firstLower firstUpper) measurableSet_Ioc
      (fun _ member => firstPositive.trans member.1), ← intervalIntegral.integral_of_le firstOrder]
    at comparison
  simp_rw [integral_longPrimeLogMeasure_Ioc,
    integral_longColumnReciprocalMeasure _ (range := Ioc secondLower secondUpper) measurableSet_Ioc
      (fun _ member => secondPositive.trans member.1), ← intervalIntegral.integral_of_le secondOrder]
    at comparison
  exact comparison.trans_eq (by ring)


#print axioms pilotLongQuarticDoublePrimeColumn_sub_integral_le

end

end UnifiedSievePilot
