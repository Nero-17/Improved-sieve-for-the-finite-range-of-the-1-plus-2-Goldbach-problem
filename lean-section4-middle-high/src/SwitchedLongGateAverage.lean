import SieveScore
import SwitchedLongDiscrepancy

namespace UnifiedSievePilot

open MeasureTheory Set Real
open scoped Classical

noncomputable section

/-- Uniform sharp lower gates recover the linear ramp, including at both knots. -/
theorem pilotLongRamps_gate_average {lower upper : ℝ} (ordered : lower < upper)
    (position : ℝ) :
    longColumnLowerRamp lower upper position =
      (∫ gate in lower..upper, if gate < position then (1 : ℝ) else 0) / (upper - lower) := by
  have widthPositive := sub_pos.mpr ordered
  have indicator_eq : (fun gate : ℝ => if gate < position then (1 : ℝ) else 0) =
      (Iio position).indicator (fun _ => (1 : ℝ)) := by
    funext gate
    simp [Set.indicator_apply]
  rw [indicator_eq, intervalIntegral.integral_of_le ordered.le,
    setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  unfold longColumnLowerRamp
  by_cases below : position ≤ lower
  · have intersection : Ioc lower upper ∩ Iio position = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ member => (not_lt_of_ge (below.trans member.1.1.le)) member.2
    rw [intersection, measureReal_empty, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr below) widthPositive.le)]
    norm_num
  · by_cases above : upper < position
    · have intersection : Ioc lower upper ∩ Iio position = Ioc lower upper :=
        inter_eq_left.mpr fun _ member => member.2.trans_lt above
      have quotient : 1 ≤ (position - lower) / (upper - lower) :=
        (le_div_iff₀ widthPositive).mpr (by linarith)
      rw [intersection, Real.volume_real_Ioc_of_le ordered.le, div_self widthPositive.ne',
        max_eq_right (zero_le_one.trans quotient), min_eq_left quotient]
    · have middleLeft : lower < position := lt_of_not_ge below
      have middleRight : position ≤ upper := le_of_not_gt above
      have intersection : Ioc lower upper ∩ Iio position = Ioo lower position := by
        ext gate
        constructor
        · exact fun member => ⟨member.1.1, member.2⟩
        · exact fun member => ⟨⟨member.1, member.2.le.trans middleRight⟩, member.2⟩
      have quotientLower := div_nonneg (sub_nonneg.mpr middleLeft.le) widthPositive.le
      have quotientUpper : (position - lower) / (upper - lower) ≤ 1 :=
        (div_le_iff₀ widthPositive).mpr (by linarith)
      have volumeOpen : volume.real (Ioo lower position) = position - lower := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr middleLeft.le)]
      rw [intersection, volumeOpen, max_eq_right quotientLower, min_eq_right quotientUpper]

def pilotLongPrimeWindow (lower upper : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime

def longQuarticPrimePairWeight (length center : ℝ) (first second : ℕ) : ℝ :=
  ChenSections.MiddleRevised.longColumnQuarticWeight length (center - log (second : ℝ)) (log (first : ℝ)) /
    (first : ℝ) / (second : ℝ)

private def strictGate (gate position : ℝ) : ℝ := if gate < position then 1 else 0

private theorem strictGate_measurable (position : ℝ) : Measurable (fun gate => strictGate gate position) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem pilotLongPrimeWindow_filter_eq {lower gate upper : ℝ} (above : lower ≤ gate) :
    (pilotLongPrimeWindow lower upper).filter (fun prime : ℕ => gate < log (prime : ℝ)) =
      pilotLongPrimeWindow gate upper := by
  ext prime
  by_cases isPrime : prime.Prime
  · have primePositive : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    simp only [pilotLongPrimeWindow, Finset.mem_filter, isPrime, and_true, Finset.mem_Ioc,
      Nat.floor_lt (exp_pos lower).le, Nat.floor_lt (exp_pos gate).le, lt_log_iff_exp_lt primePositive]
    constructor
    · exact fun member => ⟨member.2, member.1.2⟩
    · exact fun member => ⟨⟨(exp_le_exp.mpr above).trans_lt member.1, member.2⟩, member.1⟩
  · simp [pilotLongPrimeWindow, isPrime]

/-- The double reciprocal-prime sum with both linear lower ramps. -/
def pilotLongRampedPrimeColumns
    (length center firstLower firstSharp firstUpper secondLower secondSharp secondUpper : ℝ) : ℝ :=
  ∑ second ∈ pilotLongPrimeWindow secondLower secondUpper,
    ∑ first ∈ pilotLongPrimeWindow firstLower firstUpper,
      longQuarticPrimePairWeight length center first second *
        longColumnLowerRamp firstLower firstSharp (log (first : ℝ)) *
        longColumnLowerRamp secondLower secondSharp (log (second : ℝ))

/-- The double reciprocal-prime sum for sharp gates and fixed upper caps. -/
def pilotLongSharpPrimeColumns (length center firstGate firstUpper secondGate secondUpper : ℝ) : ℝ :=
  ∑ second ∈ pilotLongPrimeWindow secondGate secondUpper,
    ∑ first ∈ pilotLongPrimeWindow firstGate firstUpper, longQuarticPrimePairWeight length center first second

/-- Lebesgue measure on the rectangle of the two sharp-gate parameters. -/
def pilotLongGatePairMeasure (firstLower firstSharp secondLower secondSharp : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc firstLower firstSharp)).prod (volume.restrict (Ioc secondLower secondSharp))

instance (firstLower firstSharp secondLower secondSharp : ℝ) :
    IsFiniteMeasure (pilotLongGatePairMeasure firstLower firstSharp secondLower secondSharp) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc firstLower firstSharp)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc secondLower secondSharp)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  unfold pilotLongGatePairMeasure
  infer_instance

/-- The actual ramped finite sum is the normalized integral of its sharp-gate sums. -/
theorem pilotLongRampedPrimeColumns_gateAverage
    {length center firstLower firstSharp firstUpper secondLower secondSharp secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (firstRamp : firstLower < firstSharp)
    (secondRamp : secondLower < secondSharp) :
    Integrable (fun z : ℝ × ℝ => pilotLongSharpPrimeColumns length center z.1 firstUpper z.2 secondUpper)
        (pilotLongGatePairMeasure firstLower firstSharp secondLower secondSharp) ∧
      (∫ z : ℝ × ℝ, pilotLongSharpPrimeColumns length center z.1 firstUpper z.2 secondUpper
          ∂pilotLongGatePairMeasure firstLower firstSharp secondLower secondSharp) /
          ((firstSharp - firstLower) * (secondSharp - secondLower)) =
        pilotLongRampedPrimeColumns length center firstLower firstSharp firstUpper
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
  let sharpSums (z : ℝ × ℝ) := ∑ second ∈ pilotLongPrimeWindow secondLower secondUpper,
    ∑ first ∈ pilotLongPrimeWindow firstLower firstUpper, gateTerm first second z
  have termIntegrable (first second : ℕ) :
      Integrable (gateTerm first second) (firstMeasure.prod secondMeasure) := by
    have measurableTerm : Measurable (gateTerm first second) :=
      (measurable_const.mul ((strictGate_measurable _).comp measurable_fst)).mul
        ((strictGate_measurable _).comp measurable_snd)
    have coefficientNonnegative : 0 ≤ longQuarticPrimePairWeight length center first second := by
      unfold longQuarticPrimePairWeight
      exact div_nonneg (div_nonneg (ChenSections.MiddleRevised.longColumnQuarticWeight_bounds lengthLarge _).1 (Nat.cast_nonneg _))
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
      pilotLongRamps_gate_average firstRamp, pilotLongRamps_gate_average secondRamp]
    simp only [firstMeasure, secondMeasure, intervalIntegral.integral_of_le firstRamp.le,
      intervalIntegral.integral_of_le secondRamp.le, strictGate]
    field_simp [firstWidthPositive.ne', secondWidthPositive.ne']
  have sharpSumsAverage :
      (∫ z, sharpSums z ∂firstMeasure.prod secondMeasure) /
          ((firstSharp - firstLower) * (secondSharp - secondLower)) =
        pilotLongRampedPrimeColumns length center firstLower firstSharp firstUpper
          secondLower secondSharp secondUpper := by
    unfold sharpSums pilotLongRampedPrimeColumns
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
      sharpSums z = ∑ second ∈ pilotLongPrimeWindow z.2 secondUpper,
        ∑ first ∈ pilotLongPrimeWindow z.1 firstUpper, longQuarticPrimePairWeight length center first second := by
    rw [← pilotLongPrimeWindow_filter_eq firstIn.1.le, ← pilotLongPrimeWindow_filter_eq secondIn.1.le]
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
      (fun z => pilotLongSharpPrimeColumns length center z.1 firstUpper z.2 secondUpper) :=
    support.mono fun z member => sharpSums_eq z member.1 member.2
  refine ⟨sharpSumsIntegrable.congr agreement, ?_⟩
  unfold pilotLongGatePairMeasure
  rwa [← integral_congr_ae agreement]


#print axioms pilotLongRampedPrimeColumns_gateAverage

end

end UnifiedSievePilot
