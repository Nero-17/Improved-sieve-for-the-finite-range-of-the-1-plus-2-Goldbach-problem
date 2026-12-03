import SprintTailSwitchedShortDiagonal
import ChenSections.MiddleRevisedLongKernelShape
import ChenSections.MiddleRevisedLongMeasures

namespace ChenSections.SectionFour

open MeasureTheory Filter Set Real ChenSections.MiddleRevised UnifiedSievePilot
open scoped Classical NNReal Topology

noncomputable section

/-- The reciprocal mass of primes in a closed real interval. -/
def sprintTailSwitchedReciprocalMassClosed (left right : ℝ) : ℝ :=
  ∑ prime ∈ (Finset.Icc ⌈left⌉₊ ⌊right⌋₊).filter Nat.Prime, 1 / (prime : ℝ)

theorem sprintTailSwitched_reciprocalEventuallyEqClosed {left : ℝ} (leftPositive : 0 < left) (right : ℝ) :
    (fun x => reciprocalPrimeMass x right) =ᶠ[𝓝[<] left]
      fun _ => sprintTailSwitchedReciprocalMassClosed left right := by
  have ceilClose : (⌈left⌉₊ : ℝ) - 1 < left := by
    linarith [Nat.ceil_lt_add_one leftPositive.le]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ceilClose),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds leftPositive)] with x xLt xClose xPositive
  change x < left at xLt
  change (⌈left⌉₊ : ℝ) - 1 < x at xClose
  change 0 < x at xPositive
  have lowerEq (prime : ℕ) : ⌊x⌋₊ < prime ↔ ⌈left⌉₊ ≤ prime := by
    rw [Nat.floor_lt xPositive.le]
    constructor
    · intro xLtPrime
      by_contra! primeLtCeil
      have : (prime : ℝ) + 1 ≤ (⌈left⌉₊ : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr primeLtCeil)
      linarith
    · intro ceilLePrime
      exact xLt.trans_le ((Nat.le_ceil left).trans (by exact_mod_cast ceilLePrime))
  unfold reciprocalPrimeMass sprintTailSwitchedReciprocalMassClosed
  apply Finset.sum_congr
  · ext prime
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, lowerEq]
  · intro prime _
    rfl

private def longPrimeIndices (upper : ℝ) : Finset ℕ :=
  (Finset.range (⌊exp upper⌋₊ + 1)).filter Nat.Prime

/-- Reciprocal prime atoms in the logarithmic coordinate up to the stated upper cutoff. -/
def sprintTailSwitchedPrimeLogMeasure (upper : ℝ) : Measure ℝ :=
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

theorem sprintTailSwitchedPrimeLogMeasure_real_Ioc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (sprintTailSwitchedPrimeLogMeasure upper).real (Ioc left right) = reciprocalPrimeMass (exp left) (exp right) := by
  rw [sprintTailSwitchedPrimeLogMeasure, longColumnAtomicMeasure_real, reciprocalPrimeMass]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Ioc (left := left) rightBelow) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, one_div]

theorem sprintTailSwitchedPrimeLogMeasure_real_Icc {left right upper : ℝ} (rightBelow : right ≤ upper) :
    (sprintTailSwitchedPrimeLogMeasure upper).real (Icc left right) =
      sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) := by
  rw [sprintTailSwitchedPrimeLogMeasure, longColumnAtomicMeasure_real, sprintTailSwitchedReciprocalMassClosed]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Icc (left := left) rightBelow) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, one_div]

theorem integral_sprintTailSwitchedPrimeLogMeasure_Ioc (weight : ℝ → ℝ) {lower upper : ℝ} :
    (∫ u in Ioc lower upper, weight u ∂sprintTailSwitchedPrimeLogMeasure upper) =
      ∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
        weight (log (prime : ℝ)) / (prime : ℝ) := by
  rw [sprintTailSwitchedPrimeLogMeasure, integral_longColumnAtomicMeasure _ _ _ _ measurableSet_Ioc]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using
      Finset.ext_iff.mp (longPrimeIndices_filter_Ioc (left := lower) (right := upper) le_rfl) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv, mul_comm]

/-- Replace a single gated prime column using the two reciprocal-mass tests. -/
theorem sprintTailSwitched_logColumn_sub_integral_le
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
  have atomicFinite : sprintTailSwitchedPrimeLogMeasure upper (Ioc lower upper) ≠ ⊤ :=
    longColumnAtomicMeasure_ne_top _ _ _ _
  have reciprocalFinite : longColumnReciprocalMeasure (Ioc lower upper) ≠ ⊤ :=
    ne_top_of_le_ne_top (longColumnReciprocalMeasure_Icc_ne_top lowerPositive)
      (measure_mono Ioc_subset_Icc_self)
  have comparison := integral_Ioc_sub_le_of_interval_discrepancy atomicFinite reciprocalFinite
    continuousWeight maximumHeight_nonneg intervalError_nonneg nonnegative bounded levelOrderConnected
    (fun {left right} leftAbove endpoints rightBelow => by
      rw [sprintTailSwitchedPrimeLogMeasure_real_Icc rightBelow,
        longColumnReciprocalMeasure_real_Icc (lowerPositive.trans leftAbove) endpoints]
      exact closedIntervalDiscrepancy leftAbove endpoints rightBelow)
    (fun {right} endpoints rightBelow => by
      rw [sprintTailSwitchedPrimeLogMeasure_real_Ioc rightBelow,
        longColumnReciprocalMeasure_real_Ioc lowerPositive endpoints]
      exact halfOpenIntervalDiscrepancy endpoints rightBelow)
  rwa [integral_sprintTailSwitchedPrimeLogMeasure_Ioc,
    integral_longColumnReciprocalMeasure weight measurableSet_Ioc
      (fun _ member => lowerPositive.trans member.1), ← intervalIntegral.integral_of_le ordered]
    at comparison


private theorem sprintTailSwitched_reciprocal_closed_logWindow [GeneralizedRiemannHypothesis]
    {left right : ℝ} (lower : 26 < left) (ordered : left ≤ right) :
    sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + 0.0001 := by
  have expOne : 1 < exp left := one_lt_exp_iff.mpr (by linarith only [lower])
  have baseline : ContinuousAt (fun x : ℝ => log right - log (log x) + 0.0001) (exp left) :=
    (continuousAt_const.sub ((continuousAt_log (log_pos expOne).ne').comp
      (continuousAt_log (exp_ne_zero left)))).add continuousAt_const
  have tends : Tendsto (fun x : ℝ => log right - log (log x) + 0.0001)
      (𝓝[<] exp left) (𝓝 (log right - log left + 0.0001)) := by
    simpa only [log_exp] using baseline.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [sprintTailSwitched_reciprocalEventuallyEqClosed (exp_pos left) (exp right),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (exp_lt_exp.mpr lower))]
    with x identity xBelow xAbove
  rw [← identity]
  have xPositive : 0 < x := (exp_pos (26 : ℝ)).trans xAbove
  have xLarge : 26 ≤ log x := (le_log_iff_exp_le xPositive).mpr xAbove.le
  have orderedLog : log x ≤ right := (log_le_iff_le_exp xPositive).mpr
    ((show x ≤ exp left from xBelow.le).trans (exp_le_exp.mpr ordered))
  simpa only [exp_log xPositive] using sprintTailSwitched_reciprocal_logWindow xLarge orderedLog

/-- The tail prime measure moves to logarithmic integration at a uniform
additive cost, including closed superlevel endpoints. -/
theorem sprintTailSwitched_logColumn_le_integral [GeneralizedRiemannHypothesis]
    {weight : ℝ → ℝ} {lower upper : ℝ}
    (lowerLarge : 26 ≤ lower) (ordered : lower ≤ upper) (continuousWeight : Continuous weight)
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ weight u)
    (bounded : ∀ u ∈ Icc lower upper, weight u ≤ 1)
    (levelOrderConnected : ∀ height ∈ Ioc 0 1, OrdConnected ({u | height ≤ weight u} ∩ Icc lower upper)) :
    (∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
      weight (log (prime : ℝ)) / (prime : ℝ)) ≤
      (∫ u in lower..upper, weight u / u) + 0.0001 := by
  have bound := sprintTailSwitched_logColumn_sub_integral_le
    (by linarith only [lowerLarge]) ordered continuousWeight (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0.0001) nonnegative bounded levelOrderConnected
    (fun interior order _ => sprintTailSwitched_reciprocal_closed_logWindow (lowerLarge.trans_lt interior) order)
    (fun order _ => sprintTailSwitched_reciprocal_logWindow lowerLarge order)
  linarith only [bound]

#print axioms sprintTailSwitched_logColumn_le_integral

end

end ChenSections.SectionFour
