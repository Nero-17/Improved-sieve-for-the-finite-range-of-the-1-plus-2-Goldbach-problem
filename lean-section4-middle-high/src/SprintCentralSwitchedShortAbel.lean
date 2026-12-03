import RevisedWideShortPrincipalFubini
import SprintCentralAbelFiniteEarly
import SprintCentralAbelMertens
import ChenSections.LowerRowProofVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ChenSections.SectionFour

open Real Set MeasureTheory ChenSections.LowerRowProof ChenSections.MiddleRevised UnifiedSievePilot
open private upperShortLongGate_positive from SprintTailHistoricalShortGeometry

noncomputable section

def upperShortLogDefect (constant u : ℝ) : ℝ :=
  shortReciprocalPrefix (exp u) - log u - constant

/-- The short-prime sum, excluding the left endpoint and including the right endpoint. -/
def upperShortPrimeColumn (weight : ℝ → ℝ) (lower upper : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
    weight (log (p : ℝ)) / (p : ℝ)

theorem shortReciprocalPrefix_monotone : Monotone shortReciprocalPrefix := by
  intro left right ordered
  rw [show shortReciprocalPrefix right = shortReciprocalPrefix left + reciprocalPrimeMass left right from
    centralHarmonicPrefix_add_mass ordered]
  unfold reciprocalPrimeMass
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => by positivity)

private theorem upperShortLogPrefix_integrable {lower upper : ℝ} :
    IntervalIntegrable (fun t => shortReciprocalPrefix (exp t)) volume lower upper :=
  (shortReciprocalPrefix_monotone.comp Real.exp_monotone).intervalIntegrable

private theorem upperShortPrimeColumn_abel {weight slope : ℝ → ℝ} {lower upper : ℝ}
    (ordered : lower ≤ upper) (terminal : weight upper = 0)
    (derivative : ∀ t ∈ Icc lower upper, HasDerivAt weight (-slope t) t)
    (continuousSlope : ContinuousOn slope (Icc lower upper)) :
    upperShortPrimeColumn weight lower upper =
      -weight lower * shortReciprocalPrefix (exp lower) +
        ∫ t in lower..upper, slope t * shortReciprocalPrefix (exp t) := by
  let coefficient (p : ℕ) : ℝ := if p.Prime then 1 / (p : ℝ) else 0
  let f (x : ℝ) := weight (log x)
  have expOrdered : exp lower ≤ exp upper := exp_le_exp.mpr ordered
  have xPositive (x : ℝ) (inside : x ∈ Icc (exp lower) (exp upper)) : 0 < x :=
    (exp_pos lower).trans_le inside.1
  have logMaps : MapsTo log (Icc (exp lower) (exp upper)) (Icc lower upper) := by
    intro x inside
    exact ⟨(le_log_iff_exp_le (xPositive x inside)).2 inside.1,
      (log_le_iff_le_exp (xPositive x inside)).2 inside.2⟩
  have derivativeX (x : ℝ) (inside : x ∈ Icc (exp lower) (exp upper)) :
      HasDerivAt f (-(slope (log x)) * x⁻¹) x :=
    (derivative _ (logMaps inside)).comp x (Real.hasDerivAt_log (xPositive x inside).ne')
  have continuousLog : ContinuousOn log (Icc (exp lower) (exp upper)) :=
    Real.continuousOn_log.mono (fun x inside => (xPositive x inside).ne')
  have continuousReciprocal : ContinuousOn (fun x : ℝ => x⁻¹) (Icc (exp lower) (exp upper)) := by
    intro x inside
    exact (continuousAt_id.inv₀ (xPositive x inside).ne').continuousWithinAt
  have derivativeIntegrable : IntegrableOn (deriv f) (Icc (exp lower) (exp upper)) := by
    apply ContinuousOn.integrableOn_Icc
    exact (((continuousSlope.comp continuousLog logMaps).neg.mul continuousReciprocal)).congr
      (fun x inside => (derivativeX x inside).deriv)
  have prefixSum (x : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, coefficient p) = shortReciprocalPrefix x := by
    rw [shortReciprocalPrefix, Finset.sum_filter]
  have weighted : upperShortPrimeColumn weight lower upper =
      ∑ p ∈ Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊, f p * coefficient p := by
    unfold upperShortPrimeColumn
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases prime : p.Prime <;> simp [coefficient, f, prime, div_eq_mul_inv]
  have partialSummation := sum_mul_eq_sub_sub_integral_mul coefficient (f := f)
    (exp_pos lower).le expOrdered (fun x inside => (derivativeX x inside).differentiableAt)
    derivativeIntegrable
  simp only [prefixSum] at partialSummation
  have substitute :
      (∫ x in Ioc (exp lower) (exp upper), deriv f x * shortReciprocalPrefix x) =
        -(∫ t in lower..upper, slope t * shortReciprocalPrefix (exp t)) := by
    rw [← intervalIntegral.integral_of_le expOrdered,
      ← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := lower) (b := upper)
        continuous_exp.continuousOn (fun t _ => hasDerivAt_exp t) (fun t _ => (exp_pos t).le),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t member
    rw [uIcc_of_le ordered] at member
    change deriv f (exp t) * shortReciprocalPrefix (exp t) * exp t = _
    rw [(derivativeX _ ⟨exp_le_exp.mpr member.1, exp_le_exp.mpr member.2⟩).deriv, log_exp]
    field_simp [(exp_pos t).ne']
  rw [weighted, partialSummation, substitute]
  simp only [f, log_exp, terminal, zero_mul, zero_sub]
  ring

private theorem upperShortContinuousColumn_abel {weight slope : ℝ → ℝ} {lower upper constant : ℝ}
    (lowerPositive : 0 < lower) (ordered : lower ≤ upper) (terminal : weight upper = 0)
    (derivative : ∀ t ∈ Icc lower upper, HasDerivAt weight (-slope t) t)
    (continuousSlope : ContinuousOn slope (Icc lower upper)) :
    (∫ t in lower..upper, weight t / t) =
      -weight lower * (log lower + constant) + ∫ t in lower..upper, slope t * (log t + constant) := by
  have logContinuous : ContinuousOn (fun t => log t + constant) (Icc lower upper) :=
    (Real.continuousOn_log.mono (fun t (inside : t ∈ Icc lower upper) =>
      (lowerPositive.trans_le inside.1).ne')).add continuousOn_const
  have weightContinuous : ContinuousOn weight (Icc lower upper) := fun t inside =>
    (derivative t inside).continuousAt.continuousWithinAt
  have logTermIntegrable : IntervalIntegrable (fun t => -(slope t * (log t + constant))) volume lower upper :=
    ((continuousSlope.mul logContinuous).neg).intervalIntegrable_of_Icc ordered
  have weightTermIntegrable : IntervalIntegrable (fun t => weight t / t) volume lower upper :=
    (weightContinuous.div continuousOn_id
      (fun t inside => (lowerPositive.trans_le inside.1).ne')).intervalIntegrable_of_Icc ordered
  have productDerivative (u : ℝ) (inside : u ∈ Icc lower upper) :
      HasDerivAt (fun t => weight t * (log t + constant))
        (-(slope u * (log u + constant)) + weight u / u) u := by
    convert (derivative u inside).fun_mul
      ((Real.hasDerivAt_log (lowerPositive.trans_le inside.1).ne').add_const constant) using 1
    simp [div_eq_mul_inv, neg_mul]
  have productRule := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t inside => productDerivative t (uIcc_of_le ordered ▸ inside))
    (logTermIntegrable.add weightTermIntegrable)
  rw [intervalIntegral.integral_add logTermIntegrable weightTermIntegrable,
    intervalIntegral.integral_neg, terminal, zero_mul, zero_sub] at productRule
  linarith only [productRule]

/-- Signed Abel summation for a smooth short weight that vanishes at the upper endpoint. -/
theorem upperShortColumn_signed_abel {weight slope : ℝ → ℝ} {lower upper constant : ℝ}
    (lowerPositive : 0 < lower) (ordered : lower ≤ upper) (terminal : weight upper = 0)
    (derivative : ∀ t ∈ Icc lower upper, HasDerivAt weight (-slope t) t)
    (continuousSlope : ContinuousOn slope (Icc lower upper)) :
    upperShortPrimeColumn weight lower upper - (∫ t in lower..upper, weight t / t) =
      -weight lower * upperShortLogDefect constant lower +
        ∫ t in lower..upper, slope t * upperShortLogDefect constant t := by
  have logContinuous : ContinuousOn (fun t => log t + constant) (Icc lower upper) :=
    (Real.continuousOn_log.mono (fun t (inside : t ∈ Icc lower upper) =>
      (lowerPositive.trans_le inside.1).ne')).add continuousOn_const
  have prefixIntegrable : IntervalIntegrable (fun t => slope t * shortReciprocalPrefix (exp t)) volume lower upper :=
    upperShortLogPrefix_integrable.continuousOn_mul (uIcc_of_le ordered ▸ continuousSlope)
  have constantIntegrable : IntervalIntegrable (fun t => slope t * (log t + constant)) volume lower upper :=
    (continuousSlope.mul logContinuous).intervalIntegrable_of_Icc ordered
  have difference : (∫ t in lower..upper, slope t * upperShortLogDefect constant t) =
      (∫ t in lower..upper, slope t * shortReciprocalPrefix (exp t)) -
        ∫ t in lower..upper, slope t * (log t + constant) := by
    rw [← intervalIntegral.integral_sub prefixIntegrable constantIntegrable]
    apply intervalIntegral.integral_congr
    intro t _
    change slope t * (shortReciprocalPrefix (exp t) - log t - constant) = _
    ring
  rw [upperShortPrimeColumn_abel ordered terminal derivative continuousSlope,
    upperShortContinuousColumn_abel (constant := constant) lowerPositive ordered terminal derivative continuousSlope,
    difference, upperShortLogDefect]
  ring

def upperShortDiagonalError (length radius longGate : ℝ) : ℝ :=
  upperShortPrimeColumn (upperShortDiagonalWeight length radius longGate) (upperShortStart length)
      (upperShortFinish length radius longGate) -
    ∫ t in Ioc (upperShortStart length) (upperShortFinish length radius longGate),
      upperShortDiagonalWeight length radius longGate t / t

private def shortDiagonalArgument (length radius longGate u : ℝ) : ℝ :=
  (radius - u / length - 2 * longGate) / longGate

private def shortDiagonalKernel (x : ℝ) : ℝ := 2 * log (1 + x) / (2 + x)

private def shortDiagonalKernelSlope (x : ℝ) : ℝ :=
  2 * ((1 + x)⁻¹ * (2 + x) - log (1 + x)) / (2 + x)^2

private def upperShortSmoothWeight (length radius longGate u : ℝ) : ℝ :=
  shortDiagonalKernel (shortDiagonalArgument length radius longGate u) / (4 * longGate)

def upperShortDiagonalSlope (length radius longGate u : ℝ) : ℝ :=
  shortDiagonalKernelSlope (shortDiagonalArgument length radius longGate u) /
    (4 * longGate^2 * length)

private theorem upperShortStart_positive {length : ℝ} (positive : 0 < length) :
    0 < upperShortStart length := mul_pos (by norm_num [upperShortAlpha]) positive

private theorem upperShortSupport_ordered {length radius longGate : ℝ} (lengthNonnegative : 0 ≤ length)
    (support : upperShortAlpha + 2 * longGate ≤ radius) :
    upperShortStart length ≤ upperShortFinish length radius longGate := by
  unfold upperShortStart upperShortFinish
  rw [mul_comm upperShortAlpha]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr support) lengthNonnegative

private theorem shortDiagonalArgument_mem_Icc {length radius longGate u : ℝ} (lengthPositive : 0 < length)
    (longLower : upperShortLongGate ≤ longGate) (radiusLe : radius ≤ 1)
    (inside : u ∈ Icc (upperShortStart length) (upperShortFinish length radius longGate)) :
    shortDiagonalArgument length radius longGate u ∈ Icc (0 : ℝ) 1 := by
  have longPositive := upperShortLongGate_positive.trans_le longLower
  have fromStart : upperShortAlpha ≤ u / length := (le_div_iff₀ lengthPositive).2 inside.1
  have fromFinish : u / length ≤ radius - 2 * longGate := (div_le_iff₀ lengthPositive).2
    (by simpa [upperShortFinish, mul_comm] using inside.2)
  have geometry : 1 - upperShortAlpha ≤ 3 * upperShortLongGate := by
    norm_num [upperShortAlpha, upperShortLongGate]
  have longBound := geometry.trans (mul_le_mul_of_nonneg_left longLower (by norm_num : (0 : ℝ) ≤ 3))
  constructor
  · exact div_nonneg (by linarith only [fromFinish]) longPositive.le
  · exact (div_le_iff₀ longPositive).2 (by linarith only [fromStart, radiusLe, longBound])

private theorem shortDiagonalKernel_hasDerivAt {x : ℝ} (nonnegative : 0 ≤ x) :
    HasDerivAt shortDiagonalKernel (shortDiagonalKernelSlope x) x := by
  have shiftOne : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
  have shiftTwo : HasDerivAt (fun t : ℝ => 2 + t) 1 x := (hasDerivAt_id' x).const_add 2
  have logarithm := shiftOne.log (by linarith : 1 + x ≠ 0)
  have quotient := (logarithm.const_mul 2).fun_div shiftTwo (by linarith : 2 + x ≠ 0)
  have value : (2 * (1 / (1 + x)) * (2 + x) - 2 * log (1 + x) * 1) / (2 + x)^2 =
      shortDiagonalKernelSlope x := by
    unfold shortDiagonalKernelSlope
    simp only [one_div, mul_one]
    ring
  unfold shortDiagonalKernel
  simpa only [value] using quotient

private theorem shortDiagonalKernelSlope_bounds {x : ℝ} (inside : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ shortDiagonalKernelSlope x ∧ shortDiagonalKernelSlope x ≤ 1 := by
  have shiftOne : 0 < 1 + x := by linarith [inside.1]
  have shiftTwo : 0 < 2 + x := by linarith [inside.1]
  have logUpper : log (1 + x) ≤ 1 :=
    (Real.log_le_sub_one_of_pos shiftOne).trans (by linarith [inside.2])
  have logLower : 0 ≤ log (1 + x) := Real.log_nonneg (by linarith [inside.1])
  have ratioLower : 1 ≤ (1 + x)⁻¹ * (2 + x) := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ shiftOne).2 (by linarith)
  have inverseUpper : (1 + x)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ shiftOne).2 (by linarith [inside.1])
  have ratioUpper := mul_le_mul_of_nonneg_right inverseUpper shiftTwo.le
  unfold shortDiagonalKernelSlope
  constructor
  · exact div_nonneg (by linarith only [ratioLower, logUpper]) (sq_nonneg _)
  · apply (div_le_iff₀ (sq_pos_of_pos shiftTwo)).2
    nlinarith only [ratioUpper, logLower, mul_nonneg inside.1 shiftTwo.le]

private theorem upperShortSmoothWeight_eq {length radius longGate u : ℝ} (longPositive : 0 < longGate)
    (nonnegative : 0 ≤ shortDiagonalArgument length radius longGate u) :
    upperShortSmoothWeight length radius longGate u = upperShortDiagonalWeight length radius longGate u := by
  unfold upperShortDiagonalWeight upperShortSmoothWeight
  rw [longGateDensity_diagonal_eq_radialKernel longPositive]
  change shortDiagonalKernel (shortDiagonalArgument length radius longGate u) / (4 * longGate) =
    radialKernel (shortDiagonalArgument length radius longGate u) / longGate / 4
  have equal : shortDiagonalKernel (shortDiagonalArgument length radius longGate u) =
      radialKernel (shortDiagonalArgument length radius longGate u) := by
    rcases nonnegative.eq_or_lt with zero | positive
    · simp [shortDiagonalKernel, radialKernel, zero.symm]
    · simp [shortDiagonalKernel, radialKernel, positive]
  rw [equal, div_div, mul_comm longGate]

private theorem upperShortSmoothWeight_hasDerivAt {length radius longGate u : ℝ}
    (lengthPositive : 0 < length) (longPositive : 0 < longGate)
    (nonnegative : 0 ≤ shortDiagonalArgument length radius longGate u) :
    HasDerivAt (upperShortSmoothWeight length radius longGate)
      (-upperShortDiagonalSlope length radius longGate u) u := by
  have argument : HasDerivAt (shortDiagonalArgument length radius longGate) ((-(1 / length)) / longGate) u :=
    ((((hasDerivAt_id' u).div_const length).const_sub radius).sub_const (2 * longGate)).div_const longGate
  have derivative := ((shortDiagonalKernel_hasDerivAt nonnegative).comp u argument).div_const (4 * longGate)
  have value : (shortDiagonalKernelSlope (shortDiagonalArgument length radius longGate u) *
      ((-(1 / length)) / longGate)) / (4 * longGate) = -upperShortDiagonalSlope length radius longGate u := by
    unfold upperShortDiagonalSlope
    field_simp [lengthPositive.ne', longPositive.ne']
  unfold upperShortSmoothWeight
  simpa only [Function.comp_def, value] using derivative

theorem upperShortDiagonalSlope_continuousOn {length radius longGate : ℝ}
    (lengthPositive : 0 < length) (longLower : upperShortLongGate ≤ longGate) (radiusLe : radius ≤ 1) :
    ContinuousOn (upperShortDiagonalSlope length radius longGate)
      (Icc (upperShortStart length) (upperShortFinish length radius longGate)) := by
  intro u inside
  have argument := (shortDiagonalArgument_mem_Icc lengthPositive longLower radiusLe inside).1
  have shiftOne : 0 < 1 + shortDiagonalArgument length radius longGate u := by linarith
  have shiftTwo : 0 < 2 + shortDiagonalArgument length radius longGate u := by linarith
  have longPositive := upperShortLongGate_positive.trans_le longLower
  apply ContinuousAt.continuousWithinAt
  unfold upperShortDiagonalSlope shortDiagonalKernelSlope shortDiagonalArgument
  fun_prop (disch := first | exact shiftOne.ne' | exact pow_ne_zero _ shiftTwo.ne' | positivity)

theorem upperShortDiagonalSlope_bounds {length radius longGate u : ℝ} (lengthPositive : 0 < length)
    (longLower : upperShortLongGate ≤ longGate) (radiusLe : radius ≤ 1)
    (inside : u ∈ Icc (upperShortStart length) (upperShortFinish length radius longGate)) :
    0 ≤ upperShortDiagonalSlope length radius longGate u ∧
      upperShortDiagonalSlope length radius longGate u ≤ 1 / (4 * upperShortLongGate^2 * length) := by
  have longPositive := upperShortLongGate_positive.trans_le longLower
  have minimumPositive := upperShortLongGate_positive
  have kernelBounds := shortDiagonalKernelSlope_bounds (shortDiagonalArgument_mem_Icc
    lengthPositive longLower radiusLe inside)
  have denominator : 4 * upperShortLongGate^2 * length ≤ 4 * longGate^2 * length := by
    gcongr
  unfold upperShortDiagonalSlope
  exact ⟨div_nonneg kernelBounds.1 (by positivity),
    (div_le_div_of_nonneg_right kernelBounds.2 (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity : 0 < 4 * upperShortLongGate^2 * length) denominator)⟩

/-- The signed Abel identity for the actual supported diagonal short column. -/
theorem upperShortDiagonalError_eq_signed {length radius longGate constant : ℝ}
    (lengthPositive : 0 < length) (longLower : upperShortLongGate ≤ longGate) (radiusLe : radius ≤ 1)
    (support : upperShortAlpha + 2 * longGate ≤ radius) :
    upperShortDiagonalError length radius longGate =
      -upperShortDiagonalWeight length radius longGate (upperShortStart length) *
        upperShortLogDefect constant (upperShortStart length) +
      ∫ t in upperShortStart length..upperShortFinish length radius longGate,
        upperShortDiagonalSlope length radius longGate t * upperShortLogDefect constant t := by
  let lower := upperShortStart length
  let upper := upperShortFinish length radius longGate
  let smooth := upperShortSmoothWeight length radius longGate
  let weight := upperShortDiagonalWeight length radius longGate
  have ordered : lower ≤ upper := upperShortSupport_ordered lengthPositive.le support
  have longPositive := upperShortLongGate_positive.trans_le longLower
  have argument (t : ℝ) (inside : t ∈ Icc lower upper) :=
    shortDiagonalArgument_mem_Icc lengthPositive longLower radiusLe inside
  have equal (t : ℝ) (inside : t ∈ Icc lower upper) : smooth t = weight t :=
    upperShortSmoothWeight_eq longPositive (argument t inside).1
  have terminal : smooth upper = 0 := by
    have argumentZero : shortDiagonalArgument length radius longGate upper = 0 := by
      unfold upper shortDiagonalArgument upperShortFinish
      field_simp [lengthPositive.ne', longPositive.ne']
      ring
    simp [smooth, upperShortSmoothWeight, argumentZero, shortDiagonalKernel]
  have primeEq : upperShortPrimeColumn weight lower upper = upperShortPrimeColumn smooth lower upper := by
    unfold upperShortPrimeColumn
    apply Finset.sum_congr rfl
    intro p present
    obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp present
    obtain ⟨left, right⟩ := Finset.mem_Ioc.mp bounds
    have pPositive : (0 : ℝ) < p := by exact_mod_cast prime.pos
    have logInside : log (p : ℝ) ∈ Icc lower upper :=
      ⟨((lt_log_iff_exp_lt pPositive).2 ((Nat.floor_lt (exp_pos lower).le).1 left)).le,
        (log_le_iff_le_exp pPositive).2 ((Nat.le_floor_iff (exp_pos upper).le).1 right)⟩
    rw [equal _ logInside]
  have integralEq : (∫ t in lower..upper, weight t / t) = ∫ t in lower..upper, smooth t / t := by
    apply intervalIntegral.integral_congr
    intro t inside
    change weight t / t = smooth t / t
    rw [equal t (uIcc_of_le ordered ▸ inside)]
  change upperShortPrimeColumn weight lower upper - (∫ t in Ioc lower upper, weight t / t) = _
  rw [← intervalIntegral.integral_of_le ordered, primeEq, integralEq,
    upperShortColumn_signed_abel (constant := constant) (upperShortStart_positive lengthPositive)
      ordered terminal (fun t inside => upperShortSmoothWeight_hasDerivAt lengthPositive longPositive
        (argument t inside).1) (upperShortDiagonalSlope_continuousOn lengthPositive longLower radiusLe),
    equal lower ⟨le_rfl, ordered⟩]

theorem upperShortLogDefect_mul_integrable {slope : ℝ → ℝ} {lower upper constant : ℝ}
    (positive : 0 < lower) (ordered : lower ≤ upper) (slopeContinuous : ContinuousOn slope (Icc lower upper)) :
    IntervalIntegrable (fun t => slope t * upperShortLogDefect constant t) volume lower upper := by
  have logContinuous : ContinuousOn log (Icc lower upper) :=
    Real.continuousOn_log.mono (fun t member => (positive.trans_le member.1).ne')
  have integrable := (upperShortLogPrefix_integrable.sub (logContinuous.intervalIntegrable_of_Icc ordered)).sub
    (intervalIntegrable_const (c := constant))
  exact integrable.continuousOn_mul (uIcc_of_le ordered ▸ slopeContinuous)

private theorem upperShort_integral_le_majorant {slope majorant : ℝ → ℝ} {lower upper constant bound : ℝ}
    (positive : 0 < lower) (ordered : lower ≤ upper)
    (slopeContinuous : ContinuousOn slope (Icc lower upper))
    (majorantContinuous : ContinuousOn majorant (Icc lower upper))
    (slopeBounds : ∀ t ∈ Icc lower upper, 0 ≤ slope t ∧ slope t ≤ bound)
    (majorantNonnegative : ∀ t ∈ Icc lower upper, 0 ≤ majorant t)
    (comparison : ∀ t ∈ Icc lower upper, upperShortLogDefect constant t ≤ majorant t) :
    (∫ t in lower..upper, slope t * upperShortLogDefect constant t) ≤ bound * ∫ t in lower..upper, majorant t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ordered
    (upperShortLogDefect_mul_integrable positive ordered slopeContinuous)
    ((continuousOn_const.mul majorantContinuous).intervalIntegrable_of_Icc ordered)
  intro t inside
  exact (mul_le_mul_of_nonneg_left (comparison t inside) (slopeBounds t inside).1).trans
    (mul_le_mul_of_nonneg_right (slopeBounds t inside).2 (majorantNonnegative t inside))

private theorem upperClosedShortPrimeColumn_eq_open_add_left {weight : ℝ → ℝ} {lower upper : ℝ}
    (ordered : lower ≤ upper) :
    upperClosedShortPrimeColumn weight lower upper = upperShortPrimeColumn weight lower upper +
      weight lower * (shortReciprocalPrefix (exp lower) - shortReciprocalPrefixBefore (exp lower)) := by
  let openIndices := (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime
  let closedIndices := (Finset.Icc ⌈exp lower⌉₊ ⌊exp upper⌋₊).filter Nat.Prime
  let atom := (Finset.Icc ⌈exp lower⌉₊ ⌊exp lower⌋₊).filter Nat.Prime
  let inclusivePrefix := (Finset.Icc 0 ⌊exp lower⌋₊).filter Nat.Prime
  let strictPrefix := (Finset.Iio ⌈exp lower⌉₊).filter Nat.Prime
  have floorOrder := Nat.floor_mono (exp_le_exp.mpr ordered)
  have columnDisjoint : Disjoint openIndices atom := by
    apply Finset.disjoint_left.mpr
    intro prime openMember atLower
    exact (not_lt_of_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp atLower).1).2)
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp openMember).1).1
  have columnSplit : closedIndices = openIndices ∪ atom := by
    ext prime
    simp only [closedIndices, openIndices, atom, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨fromLower, toUpper⟩, isPrime⟩
      rcases le_or_gt prime ⌊exp lower⌋₊ with atLower | above
      · exact Or.inr ⟨⟨fromLower, atLower⟩, isPrime⟩
      · exact Or.inl ⟨⟨above, toUpper⟩, isPrime⟩
    · rintro (⟨⟨above, toUpper⟩, isPrime⟩ | ⟨⟨fromLower, atLower⟩, isPrime⟩)
      · exact ⟨⟨Nat.ceil_le.mpr ((Nat.floor_lt (exp_pos lower).le).mp above).le, toUpper⟩, isPrime⟩
      · exact ⟨⟨fromLower, atLower.trans floorOrder⟩, isPrime⟩
  have prefixDisjoint : Disjoint strictPrefix atom := by
    apply Finset.disjoint_left.mpr
    intro prime strictMember atLower
    exact (not_lt_of_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp atLower).1).1)
      (Finset.mem_Iio.mp (Finset.mem_filter.mp strictMember).1)
  have prefixSplit : inclusivePrefix = strictPrefix ∪ atom := by
    ext prime
    simp only [inclusivePrefix, strictPrefix, atom, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Iio, Nat.zero_le, true_and]
    constructor
    · rintro ⟨toLower, isPrime⟩
      rcases lt_or_ge prime ⌈exp lower⌉₊ with before | atLower
      · exact Or.inl ⟨before, isPrime⟩
      · exact Or.inr ⟨⟨atLower, toLower⟩, isPrime⟩
    · rintro (⟨before, isPrime⟩ | ⟨⟨_, atLower⟩, isPrime⟩)
      · have primeBelow : (prime : ℝ) < exp lower := lt_of_not_ge fun greater =>
          (not_le_of_gt before) (Nat.ceil_le.mpr greater)
        exact ⟨(Nat.le_floor_iff (exp_pos lower).le).mpr primeBelow.le, isPrime⟩
      · exact ⟨atLower, isPrime⟩
  have jump : shortReciprocalPrefix (exp lower) - shortReciprocalPrefixBefore (exp lower) =
      ∑ prime ∈ atom, 1 / (prime : ℝ) := by
    change (∑ prime ∈ inclusivePrefix, 1 / (prime : ℝ)) - (∑ prime ∈ strictPrefix, 1 / (prime : ℝ)) = _
    rw [prefixSplit, Finset.sum_union prefixDisjoint]
    ring
  have weightAtAtom : (∑ prime ∈ atom, weight (log (prime : ℝ)) / (prime : ℝ)) =
      weight lower * ∑ prime ∈ atom, 1 / (prime : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro prime member
    have bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp member).1
    have atLower : (prime : ℝ) = exp lower := le_antisymm
      ((Nat.le_floor_iff (exp_pos lower).le).mp bounds.2) (Nat.ceil_le.mp bounds.1)
    rw [atLower, log_exp, mul_one_div]
  change (∑ prime ∈ closedIndices, weight (log (prime : ℝ)) / (prime : ℝ)) =
    (∑ prime ∈ openIndices, weight (log (prime : ℝ)) / (prime : ℝ)) +
      weight lower * (shortReciprocalPrefix (exp lower) - shortReciprocalPrefixBefore (exp lower))
  rw [columnSplit, Finset.sum_union columnDisjoint, weightAtAtom, jump]

/-- The signed Abel identity uses the strict short prefix at a closed lower gate. -/
theorem upperClosedShortDiagonalError_eq_signed {length radius gate constant : ℝ}
    (lengthPositive : 0 < length) (gateLower : upperShortLongGate ≤ gate) (radiusLe : radius ≤ 1)
    (support : upperShortAlpha + 2 * gate ≤ radius) :
    upperClosedShortDiagonalError length radius gate =
      -upperShortDiagonalWeight length radius gate (upperShortStart length) *
        (shortReciprocalPrefixBefore (exp (upperShortStart length)) - log (upperShortStart length) - constant) +
      ∫ u in upperShortStart length..upperShortFinish length radius gate,
        upperShortDiagonalSlope length radius gate u * upperShortLogDefect constant u := by
  have ordered : upperShortStart length ≤ upperShortFinish length radius gate := by
    unfold upperShortStart upperShortFinish
    rw [mul_comm length]
    exact mul_le_mul_of_nonneg_right (by linarith) lengthPositive.le
  have original := upperShortDiagonalError_eq_signed (constant := constant)
    lengthPositive gateLower radiusLe support
  unfold upperClosedShortDiagonalError
  rw [upperClosedShortPrimeColumn_eq_open_add_left ordered]
  calc
    _ = upperShortDiagonalError length radius gate +
        upperShortDiagonalWeight length radius gate (upperShortStart length) *
          (shortReciprocalPrefix (exp (upperShortStart length)) -
            shortReciprocalPrefixBefore (exp (upperShortStart length))) := by
      unfold upperShortDiagonalError
      ring
    _ = _ := by
      rw [original]
      unfold upperShortLogDefect
      ring

#print axioms upperClosedShortDiagonalError_eq_signed

end

end ChenSections.SectionFour
