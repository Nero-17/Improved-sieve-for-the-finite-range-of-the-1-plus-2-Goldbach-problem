import RevisedReciprocalLogWideRadialMeasure
import SprintTailHistoricalShortGeometry

namespace ChenSections.SectionFour

open MeasureTheory Set Real ChenSections.MiddleRevised

noncomputable section

/-- The short column with its physical left endpoint included. -/
def upperClosedShortPrimeColumn (weight : ℝ → ℝ) (lower upper : ℝ) : ℝ :=
  ∑ prime ∈ (Finset.Icc ⌈exp lower⌉₊ ⌊exp upper⌋₊).filter Nat.Prime,
    weight (log (prime : ℝ)) / (prime : ℝ)

/-- The closed diagonal short column's difference from its continuous reciprocal integral. -/
def upperClosedShortDiagonalError (length radius gate : ℝ) : ℝ :=
  upperClosedShortPrimeColumn (upperShortDiagonalWeight length radius gate) (upperShortStart length)
      (upperShortFinish length radius gate) -
    ∫ u in Ioc (upperShortStart length) (upperShortFinish length radius gate),
      upperShortDiagonalWeight length radius gate u / u

def upperWideShortPrimeKernel (length radius : ℝ) : ℝ :=
  ∑ prime ∈ upperSwitchShortColumnPrimes length,
    upperSwitchGateAverage (radius - log (prime : ℝ) / length) / (4 * (prime : ℝ))

private theorem upperSwitchShortPrime_log_above {length : ℝ} {prime : ℕ}
    (member : prime ∈ upperSwitchShortColumnPrimes length) :
    (337 / 3600) * length ≤ log (prime : ℝ) := by
  unfold upperSwitchShortColumnPrimes at member
  obtain ⟨interval, isPrime⟩ := Finset.mem_filter.mp member
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr isPrime.pos)).mpr
    (Nat.ceil_le.mp (Finset.mem_Icc.mp interval).1)

private theorem upperSwitchGateAverage_bounded_on_Iic_one :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ total ≤ 1, upperSwitchGateAverage total ≤ bound := by
  let diagonal (total : ℝ) := longGateDensity total (31 / 96) (31 / 96) / 4 +
    longGateDensity total (127 / 384) (127 / 384) / 2 + longGateDensity total (65 / 192) (65 / 192) / 4
  have continuous : Continuous diagonal := by
    have left : Continuous (fun t => longGateDensity t (31 / 96) (31 / 96)) :=
      longGateDensity_continuous (by norm_num) (by norm_num)
    have middle : Continuous (fun t => longGateDensity t (127 / 384) (127 / 384)) :=
      longGateDensity_continuous (by norm_num) (by norm_num)
    have right : Continuous (fun t => longGateDensity t (65 / 192) (65 / 192)) :=
      longGateDensity_continuous (by norm_num) (by norm_num)
    exact (((left.div_const 4).add (middle.div_const 2)).add (right.div_const 4))
  have zero (total : ℝ) (nonpositive : total ≤ 0) : diagonal total = 0 := by
    unfold diagonal
    have left : ¬ (31 / 96 : ℝ) + 31 / 96 < total := by linarith
    have middle : ¬ (127 / 384 : ℝ) + 127 / 384 < total := by linarith
    have right : ¬ (65 / 192 : ℝ) + 65 / 192 < total := by linarith
    simp only [longGateDensity, ite_eq_right left, ite_eq_right middle, ite_eq_right right,
      zero_div, add_zero]
  obtain ⟨bound, boundAbove⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn diagonal (Icc 0 1) from continuous.continuousOn)
  have boundNonnegative : 0 ≤ bound := by
    have h := boundAbove (mem_image_of_mem diagonal (show (0 : ℝ) ∈ Icc 0 1 by simp))
    rwa [zero 0 le_rfl] at h
  refine ⟨bound, boundNonnegative, ?_⟩
  intro total upper
  refine (upperSwitchGateAverage_le_diagonals total).trans ?_
  change diagonal total ≤ bound
  rcases le_or_gt 0 total with nonnegative | negative
  · exact boundAbove (mem_image_of_mem diagonal ⟨nonnegative, upper⟩)
  · rw [zero total negative.le]
    exact boundNonnegative

private theorem upperWideShort_term_integrable {length : ℝ} (lengthLower : 90 ≤ length)
    {prime : ℕ} (member : prime ∈ upperSwitchShortColumnPrimes length) :
    IntegrableOn (fun v => quarticRadialDensity length v *
      upperSwitchGateAverage ((1 - v / length) - log (prime : ℝ) / length) / (4 * (prime : ℝ)))
      (Ioi (0 : ℝ)) := by
  obtain ⟨bound, _, bounded⟩ := upperSwitchGateAverage_bounded_on_Iic_one
  have lengthPositive : 0 < length := by linarith
  have quarticLength : 25 / 12 ≤ length := by linarith
  have shortPositive : 0 < log (prime : ℝ) :=
    (mul_pos (by norm_num : (0 : ℝ) < 337 / 3600) lengthPositive).trans_le
      (upperSwitchShortPrime_log_above member)
  have densityMeasurable : Measurable (quarticRadialDensity length) := by
    unfold quarticRadialDensity
    fun_prop
  have averageMeasurable : Measurable (fun v : ℝ =>
      upperSwitchGateAverage ((1 - v / length) - log (prime : ℝ) / length)) :=
    upperSwitchGateAverage_measurable.comp (by fun_prop)
  refine ((quarticRadialDensity_integrable quarticLength).const_mul (bound / (4 * (prime : ℝ)))).mono'
    ((densityMeasurable.mul averageMeasurable).div_const _).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun v positive => ?_
  have weightNonnegative := quarticRadialDensity_nonneg quarticLength positive.le
  have argumentLe : (1 - v / length) - log (prime : ℝ) / length ≤ 1 := by
    linarith only [div_nonneg positive.le lengthPositive.le, div_nonneg shortPositive.le lengthPositive.le]
  have averageNonnegative := upperSwitchGateAverage_nonnegative ((1 - v / length) - log (prime : ℝ) / length)
  change ‖quarticRadialDensity length v *
    upperSwitchGateAverage ((1 - v / length) - log (prime : ℝ) / length) / (4 * (prime : ℝ))‖ ≤
      (bound / (4 * (prime : ℝ))) * quarticRadialDensity length v
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg weightNonnegative averageNonnegative) (by positivity))]
  rw [mul_div_assoc, mul_comm (bound / (4 * (prime : ℝ)))]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (bounded _ argumentLe) (by positivity))
    weightNonnegative

private theorem upperWideShort_integrand_eq (length : ℝ) :
    (fun v => ∑ prime ∈ upperSwitchShortColumnPrimes length, quarticRadialDensity length v *
      upperSwitchGateAverage ((1 - v / length) - log (prime : ℝ) / length) / (4 * (prime : ℝ))) =
    (fun v => quarticRadialDensity length v * upperWideShortPrimeKernel length (1 - v / length)) := by
  funext v
  unfold upperWideShortPrimeKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro prime _
  rw [mul_div_assoc]

theorem upperWideShortPrimeKernel_integrable {length : ℝ} (lengthLower : 90 ≤ length) :
    IntegrableOn (fun v => quarticRadialDensity length v * upperWideShortPrimeKernel length (1 - v / length))
      (Ioi (0 : ℝ)) := by
  rw [← upperWideShort_integrand_eq]
  exact integrable_finsetSum _ (fun _ member => upperWideShort_term_integrable lengthLower member)

/-- The finite short-prime sum commutes with the absolutely integrable radial weight. -/
theorem upperSwitchWideContinuousPrimePrincipal_eq_short_radial {length : ℝ} (lengthLower : 90 ≤ length) :
    upperSwitchWideContinuousPrimePrincipal length =
      6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperWideShortPrimeKernel length (1 - v / length)) := by
  have lengthPositive : 0 < length := by linarith
  have column (prime : ℕ) (member : prime ∈ upperSwitchShortColumnPrimes length) :
      upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / (prime : ℝ) =
        (4 / length) * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v *
          upperSwitchGateAverage ((1 - v / length) - log (prime : ℝ) / length) / (4 * (prime : ℝ))) := by
    have primeNonzero : (prime : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.mem_filter.mp member).2.ne_zero
    have argument (v : ℝ) : 1 - (log (prime : ℝ) + v) / length = (1 - v / length) - log (prime : ℝ) / length := by
      ring
    rw [upperSwitchWideContinuousAtShort_eq_radial_average lengthLower (upperSwitchShortPrime_log_above member)]
    simp_rw [argument, integral_div]
    field_simp [lengthPositive.ne', primeNonzero]
  unfold upperSwitchWideContinuousPrimePrincipal
  rw [Finset.sum_congr rfl column, ← Finset.mul_sum,
    ← integral_finsetSum _ (fun _ member => upperWideShort_term_integrable lengthLower member),
    upperWideShort_integrand_eq]
  field_simp [lengthPositive.ne']
  ring

private theorem upperClosedShortDiagonalColumn_eq_full {length radius gate : ℝ}
    (lengthPositive : 0 < length) (radiusLe : radius ≤ 1) (gateLower : upperShortLongGate ≤ gate) :
    upperClosedShortPrimeColumn (upperShortDiagonalWeight length radius gate) (upperShortStart length)
      (upperShortFinish length radius gate) =
      ∑ prime ∈ upperSwitchShortColumnPrimes length,
        upperShortDiagonalWeight length radius gate (log (prime : ℝ)) / (prime : ℝ) := by
  have endLe : upperShortFinish length radius gate ≤ (1 - 2 * (31 / 96)) * length := by
    unfold upperShortFinish
    rw [mul_comm length]
    apply mul_le_mul_of_nonneg_right _ lengthPositive.le
    linarith [show (31 / 96 : ℝ) ≤ gate from gateLower]
  unfold upperClosedShortPrimeColumn
  apply Finset.sum_subset
  · intro prime member
    obtain ⟨interval, isPrime⟩ := Finset.mem_filter.mp member
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp interval
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨lower, upper.trans (Nat.floor_mono (exp_le_exp.mpr endLe))⟩, isPrime⟩
  · intro prime member outside
    have selected : prime ∈ (Finset.Icc ⌈exp (upperShortStart length)⌉₊
        ⌊exp ((1 - 2 * (31 / 96)) * length)⌋₊).filter Nat.Prime := member
    obtain ⟨interval, isPrime⟩ := Finset.mem_filter.mp selected
    have beyond : ⌊exp (upperShortFinish length radius gate)⌋₊ < prime := lt_of_not_ge fun upper =>
      outside (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp interval).1, upper⟩, isPrime⟩)
    have logarithm := (lt_log_iff_exp_lt (Nat.cast_pos.mpr isPrime.pos)).mpr
      ((Nat.floor_lt (exp_pos _).le).mp beyond)
    unfold upperShortFinish at logarithm
    have unsupported : ¬ gate + gate < radius - log (prime : ℝ) / length := by
      have argument : radius - 2 * gate < log (prime : ℝ) / length :=
        (lt_div_iff₀ lengthPositive).mpr (by simpa [mul_comm] using logarithm)
      linarith
    simp only [upperShortDiagonalWeight, longGateDensity, ite_eq_right unsupported, zero_div]

/-- Rescaling the supported short reciprocal integral gives precisely the normalized radial node. -/
theorem upperShortDiagonalContinuous_eq_radialB {length radius gate : ℝ} (lengthPositive : 0 < length) :
    (∫ u in Ioc (upperShortStart length) (upperShortFinish length radius gate),
      upperShortDiagonalWeight length radius gate u / u) = radialB radius upperShortAlpha gate := by
  by_cases ordered : upperShortAlpha ≤ radius - 2 * gate
  · have physicalOrder : upperShortStart length ≤ upperShortFinish length radius gate := by
      unfold upperShortStart upperShortFinish
      rw [mul_comm length]
      exact mul_le_mul_of_nonneg_right ordered lengthPositive.le
    have scale : (∫ u in upperShortStart length..upperShortFinish length radius gate,
        upperShortDiagonalWeight length radius gate u / u) = length *
        ∫ u in upperShortAlpha..(radius - 2 * gate), upperShortDiagonalWeight length radius gate (u * length) / (u * length) := by
      simpa only [smul_eq_mul, upperShortStart, upperShortFinish, mul_comm length (radius - 2 * gate)]
        using (intervalIntegral.smul_integral_comp_mul_right (a := upperShortAlpha) (b := radius - 2 * gate)
          (fun u => upperShortDiagonalWeight length radius gate u / u) length).symm
    rw [← intervalIntegral.integral_of_le physicalOrder, scale, ← intervalIntegral.integral_const_mul]
    unfold radialB
    rw [← intervalIntegral.integral_of_le ordered, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u member
    rw [uIcc_of_le ordered] at member
    have uPositive := (by norm_num [upperShortAlpha] : 0 < upperShortAlpha).trans_le member.1
    change length * (longGateDensity (radius - u * length / length) gate gate / 4 / (u * length)) =
      longGateDensity (radius - u) gate gate / u / 4
    rw [mul_div_cancel_right₀ _ lengthPositive.ne']
    field_simp [lengthPositive.ne', uPositive.ne']
  · have normalizedBack : radius - 2 * gate ≤ upperShortAlpha := (lt_of_not_ge ordered).le
    have physicalBack : upperShortFinish length radius gate ≤ upperShortStart length := by
      unfold upperShortStart upperShortFinish
      rw [mul_comm length]
      exact mul_le_mul_of_nonneg_right normalizedBack lengthPositive.le
    have physicalEmpty : Ioc (upperShortStart length) (upperShortFinish length radius gate) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ member => (not_lt_of_ge (member.2.trans physicalBack)) member.1
    have normalizedEmpty : Ioc upperShortAlpha (radius - 2 * gate) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ member => (not_lt_of_ge (member.2.trans normalizedBack)) member.1
    simp [radialB, physicalEmpty, normalizedEmpty]

private theorem upperWideShortPrimeKernel_le_three_closed {length radius : ℝ}
    (lengthPositive : 0 < length) (radiusLe : radius ≤ 1) :
    upperWideShortPrimeKernel length radius ≤
      upperClosedShortPrimeColumn (upperShortDiagonalWeight length radius (31 / 96)) (upperShortStart length)
          (upperShortFinish length radius (31 / 96)) / 4 +
      upperClosedShortPrimeColumn (upperShortDiagonalWeight length radius (127 / 384)) (upperShortStart length)
          (upperShortFinish length radius (127 / 384)) / 2 +
      upperClosedShortPrimeColumn (upperShortDiagonalWeight length radius (65 / 192)) (upperShortStart length)
          (upperShortFinish length radius (65 / 192)) / 4 := by
  rw [upperClosedShortDiagonalColumn_eq_full lengthPositive radiusLe (by norm_num [upperShortLongGate]),
    upperClosedShortDiagonalColumn_eq_full lengthPositive radiusLe (by norm_num [upperShortLongGate]),
    upperClosedShortDiagonalColumn_eq_full lengthPositive radiusLe (by norm_num [upperShortLongGate])]
  unfold upperWideShortPrimeKernel
  simp only [Finset.sum_div]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro prime _
  refine (div_le_div_of_nonneg_right (upperSwitchGateAverage_le_diagonals (radius - log (prime : ℝ) / length))
    (by positivity : 0 ≤ 4 * (prime : ℝ))).trans_eq ?_
  unfold upperShortDiagonalWeight
  ring

/-- A uniform closed-diagonal Abel charge passes through the radial mass bound. -/
theorem upperSwitch_shortReplacement_of_closedDiagonalError_fee {length fee : ℝ}
    (lengthLower : 90 ≤ length) (feeNonnegative : 0 ≤ fee)
    (diagonalCharge : ∀ radius ≤ 1, ∀ gate ∈ Icc (31 / 96 : ℝ) (65 / 192),
      length * upperClosedShortDiagonalError length radius gate ≤ fee) :
    upperSwitchWideContinuousPrimePrincipal length ≤
      6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperSwitchRadialB (1 - v / length)) +
        fee / length := by
  have lengthPositive : 0 < length := by linarith
  have quarticLength : 25 / 12 ≤ length := by linarith
  have node (radius : ℝ) (radiusLe : radius ≤ 1) (gate : ℝ) (member : gate ∈ Icc (31 / 96 : ℝ) (65 / 192)) :
      upperClosedShortPrimeColumn (upperShortDiagonalWeight length radius gate) (upperShortStart length)
          (upperShortFinish length radius gate) ≤ radialB radius upperShortAlpha gate + fee / length := by
    have errorBound : upperClosedShortDiagonalError length radius gate ≤ fee / length :=
      (le_div_iff₀ lengthPositive).mpr (by
        simpa only [mul_comm] using diagonalCharge radius radiusLe gate member)
    rw [upperClosedShortDiagonalError, upperShortDiagonalContinuous_eq_radialB lengthPositive] at errorBound
    linarith only [errorBound]
  have kernelBound (radius : ℝ) (radiusLe : radius ≤ 1) :
      upperWideShortPrimeKernel length radius ≤ upperSwitchRadialB radius + fee / length := by
    have three := upperWideShortPrimeKernel_le_three_closed lengthPositive radiusLe
    have left := node radius radiusLe (31 / 96) (by norm_num)
    have middle := node radius radiusLe (127 / 384) (by norm_num)
    have right := node radius radiusLe (65 / 192) (by norm_num)
    unfold upperSwitchRadialB
    unfold upperShortAlpha at left middle right
    linarith only [three, left, middle, right]
  have mainIntegrable := upperSwitch_radialWeight_integrable lengthLower
  have feeIntegrable := (quarticRadialDensity_integrable quarticLength).mul_const (fee / length)
  have comparison := setIntegral_mono_on (upperWideShortPrimeKernel_integrable lengthLower)
    (mainIntegrable.add feeIntegrable) measurableSet_Ioi (fun v positive => by
      simp only [Pi.add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (kernelBound _ (sub_le_self _ (div_nonneg positive.le lengthPositive.le)))
        (quarticRadialDensity_nonneg quarticLength positive.le))
  simp only [Pi.add_apply] at comparison
  rw [integral_add mainIntegrable feeIntegrable, integral_mul_const] at comparison
  have mass : (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v) ≤ 1 / 6 := by
    have nonnegative : 0 ≤ 79 / (105 * length) := by positivity
    linarith only [quarticRadialDensity_mass length, nonnegative]
  have scaled := mul_le_mul_of_nonneg_right mass (div_nonneg feeNonnegative lengthPositive.le)
  rw [upperSwitchWideContinuousPrimePrincipal_eq_short_radial lengthLower]
  linarith only [comparison, scaled]

/-- The uniform short-column charge used by the upper-range principal assembly. -/
theorem upperSwitch_shortReplacement_of_closedDiagonalError {length : ℝ} (lengthLower : 90 ≤ length)
    (diagonalCharge : ∀ radius ≤ 1, ∀ gate ∈ Icc (31 / 96 : ℝ) (65 / 192),
      length * upperClosedShortDiagonalError length radius gate ≤ 0.018033) :
    upperSwitchWideContinuousPrimePrincipal length ≤
      6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperSwitchRadialB (1 - v / length)) +
        0.018033 / length :=
  upperSwitch_shortReplacement_of_closedDiagonalError_fee lengthLower (by norm_num) diagonalCharge

#print axioms upperSwitchWideContinuousPrimePrincipal_eq_short_radial
#print axioms upperShortDiagonalContinuous_eq_radialB
#print axioms upperSwitch_shortReplacement_of_closedDiagonalError_fee
#print axioms upperSwitch_shortReplacement_of_closedDiagonalError

end

end ChenSections.SectionFour
