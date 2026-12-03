import SprintTailSwitchedRadialReciprocal
import ChenSections.MiddleRevisedLongKernelShape
import ChenSections.MiddleRevisedLongMeasures

namespace ChenSections.SectionFour

open UnifiedSievePilot (sprintTailRadialReciprocalFee sprintTailRadialReciprocalFee_nonneg
  sprintTailRadial_reciprocalClosed_le sprintTailRadial_reciprocal_le)
open MeasureTheory Set Real ChenSections.MiddleRevised
open scoped Classical NNReal

noncomputable section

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
    (longPrimeLogMeasure upper).real (Ioc left right) = reciprocalPrimeMass (exp left) (exp right) := by
  rw [longPrimeLogMeasure, longColumnAtomicMeasure_real, reciprocalPrimeMass]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Ioc (left := left) rightBelow) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, one_div]

theorem longPrimeLogMeasure_real_Icc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (longPrimeLogMeasure upper).real (Icc left right) =
      sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) := by
  rw [longPrimeLogMeasure, longColumnAtomicMeasure_real, sprintTailSwitchedReciprocalMassClosed]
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
      sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + intervalError)
    (halfOpenIntervalDiscrepancy : ∀ {right}, lower ≤ right → right ≤ upper →
      reciprocalPrimeMass (exp lower) (exp right) ≤ log right - log lower + intervalError) :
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

/-- A single long column with the uniform revised reciprocal-prime error. -/
theorem revisedLongPrimeColumn_sub_integral_le [GeneralizedRiemannHypothesis]
    {weight : ℝ → ℝ} {threshold lower upper maximumHeight : ℝ}
    (thresholdBound : 26 ≤ threshold) (lowerAbove : threshold ≤ lower) (ordered : lower ≤ upper)
    (continuousWeight : Continuous weight) (maximumHeight_nonneg : 0 ≤ maximumHeight)
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ weight u)
    (bounded : ∀ u ∈ Icc lower upper, weight u ≤ maximumHeight)
    (levelOrderConnected : ∀ height ∈ Ioc 0 maximumHeight,
      OrdConnected ({u | height ≤ weight u} ∩ Icc lower upper)) :
    (∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
      weight (log (prime : ℝ)) / (prime : ℝ)) -
      (∫ u in lower..upper, weight u / u) ≤ maximumHeight * sprintTailRadialReciprocalFee threshold := by
  have thresholdPositive : 0 < threshold := by linarith
  apply longPrimeColumn_sub_integral_le_of_log_discrepancy
    (thresholdPositive.trans_le lowerAbove) ordered continuousWeight maximumHeight_nonneg
    (sprintTailRadialReciprocalFee_nonneg thresholdPositive.le) nonnegative bounded levelOrderConnected
  · intro left right interior orderedEndpoints _
    exact sprintTailRadial_reciprocalClosed_le thresholdBound (lowerAbove.trans_lt interior) orderedEndpoints
  · intro right orderedEndpoints _
    exact sprintTailRadial_reciprocal_le thresholdBound lowerAbove orderedEndpoints

/-- The R009 long-column replacement for the quartic radial weight. -/
theorem revisedLongQuarticPrimeColumn_sub_integral_le [GeneralizedRiemannHypothesis]
    {length center threshold lower upper : ℝ}
    (lengthLarge : 25 / 12 < length) (thresholdBound : 26 ≤ threshold)
    (lowerAbove : threshold ≤ lower) (ordered : lower ≤ upper) :
    (∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
      longColumnQuarticWeight length center (log (prime : ℝ)) / (prime : ℝ)) -
      (∫ u in lower..upper, longColumnQuarticWeight length center u / u) ≤
        (4 / 27) * sprintTailRadialReciprocalFee threshold := by
  apply revisedLongPrimeColumn_sub_integral_le thresholdBound lowerAbove ordered
    (longColumnQuarticWeight_continuous length center) (by norm_num)
    (fun u _ => (longColumnQuarticWeight_bounds (center := center) lengthLarge u).1)
    (fun u _ => (longColumnQuarticWeight_bounds (center := center) lengthLarge u).2)
  intro height member
  exact (longColumnQuarticWeight_level_ordConnected lengthLarge member.1).inter inferInstance

#print axioms longPrimeLogMeasure_real_Ioc
#print axioms longPrimeLogMeasure_real_Icc
#print axioms integral_longPrimeLogMeasure_Ioc
#print axioms longPrimeColumn_sub_integral_le_of_log_discrepancy
#print axioms revisedLongPrimeColumn_sub_integral_le
#print axioms revisedLongQuarticPrimeColumn_sub_integral_le

end

end ChenSections.SectionFour
