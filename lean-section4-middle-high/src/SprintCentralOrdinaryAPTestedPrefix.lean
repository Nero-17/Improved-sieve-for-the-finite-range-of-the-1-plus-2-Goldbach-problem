import SprintCentralOrdinaryAPSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace UnifiedSievePilot

open Real MeasureTheory

noncomputable section

/-- A retained Rosser prefix has the exact pointwise dependence on the
uniform draw of its last tested prime. The exterior mark is included
in the prefix product and is charged against the same physical level. -/
theorem centralOrdinary_testedPrefix_effectiveSupport {length factor level exterior : ℝ}
    (lengthPositive : 0 < length) (factorPositive : 0 < factor)
    (factorUpper : factor ≤ 1) (exteriorLower : 1 ≤ exterior)
    (levelBound : log exterior + level ≤ (19 / 40) * length)
    {sample : ℕ → ℝ} {parity : OrdinaryParity} {before suffix : List ℕ} {prime : ℕ}
    (beforePositive : ∀ p ∈ before, 0 < p)
    (beforeLabel : ∀ p ∈ before, factor * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p)
    (passing : ordinaryRosserPasses parity (fun p => ordinaryPhysicalLabel length sample p / length)
      (level / length) (before ++ prime :: suffix))
    (tested : parity.tested (1 + before.length)) :
    exterior * (before.map (fun p : ℕ => (p : ℝ))).prod /
        exp (((19 / 40) / factor) * length) ≤
      exp (-(3 * ordinaryPhysicalLabel length sample prime / factor)) := by
  let label (p : ℕ) := ordinaryPhysicalLabel length sample p / length
  have normalizedFactor : 0 < factor / length := div_pos factorPositive lengthPositive
  have exponent : factor / length * log exterior ≤ log exterior / length := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (log_nonneg exteriorLower) factorUpper)
      lengthPositive.le
  have previous (p : ℕ) (member : p ∈ before) : factor / length * log (p : ℝ) ≤ label p := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (beforeLabel p member) lengthPositive.le
  have fromStart : ordinaryRosserPassesFrom parity label
      ((log exterior + level) / length) 1 (log exterior / length) (before ++ prime :: suffix) := by
    have shifted : ∀ (word : List ℕ) (position : ℕ) (previousSum : ℝ),
        ordinaryRosserPassesFrom parity label (level / length) position previousSum word →
        ordinaryRosserPassesFrom parity label ((log exterior + level) / length)
          position (log exterior / length + previousSum) word := by
      intro word
      induction word with
      | nil => simp [ordinaryRosserPassesFrom]
      | cons p rest recurse =>
        intro position previousSum accepted
        change (_ ∧ _) at accepted
        change (_ ∧ _)
        constructor
        · intro check
          have bound := accepted.1 check
          linarith only [bound, add_div (log exterior) level length]
        · rw [add_assoc]
          exact recurse _ _ accepted.2
    simpa only [add_zero] using shifted (before ++ prime :: suffix) 1 0 passing
  have cutoff := tail_rosser_tested_prefix_product_lt parity label normalizedFactor
    (zero_lt_one.trans_le exteriorLower) exponent beforePositive previous fromStart tested
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [← exp_add]
  refine cutoff.le.trans (exp_le_exp.mpr ?_)
  have normalized : ((log exterior + level) / length - 3 * label prime) / (factor / length) =
      (log exterior + level - 3 * ordinaryPhysicalLabel length sample prime) / factor := by
    unfold label
    field_simp [lengthPositive.ne', factorPositive.ne']
  rw [normalized, show (19 / 40 : ℝ) / factor * length =
    ((19 / 40) * length) / factor by ring, ← neg_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [levelBound]) factorPositive.le

/-- The last-coordinate average preserves the exponential saving
from retaining the draw dependence in the physical prefix cutoff. -/
theorem centralOrdinary_lastTestedDraw_average {charge density : ℝ}
    (chargePositive : 0 < charge) (densityPositive : 0 < density) (densitySmall : density < 1) :
    (∫ x in (0 : ℝ)..1, exp (-(charge / (1 - density * x)))) ≤
      exp (-charge) * (1 - exp (-(charge * density))) / (charge * density) := by
  have denominator (x : ℝ) (member : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - density * x := by
    have bound := mul_le_mul_of_nonneg_left member.2 densityPositive.le
    linarith only [densitySmall, bound]
  have denominatorNonzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - density * x ≠ 0 :=
    fun x member => (denominator x member).ne'
  have trendContinuous : Continuous (fun x : ℝ => 1 - density * x) := by fun_prop
  have quotientContinuous : ContinuousOn (fun x : ℝ => charge / (1 - density * x)) (Set.Icc 0 1) :=
    continuousOn_const.div trendContinuous.continuousOn denominatorNonzero
  have mainContinuous : ContinuousOn (fun x : ℝ => exp (-(charge / (1 - density * x)))) (Set.Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn quotientContinuous.neg
  have capContinuous : Continuous (fun x : ℝ => exp (-charge) * exp (-(charge * density) * x)) := by fun_prop
  have comparable (x : ℝ) (member : x ∈ Set.Icc (0 : ℝ) 1) :
      exp (-(charge / (1 - density * x))) ≤ exp (-charge) * exp (-(charge * density) * x) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have product : (charge + charge * density * x) * (1 - density * x) ≤ charge := by
      nlinarith only [mul_nonneg chargePositive.le (sq_nonneg (density * x))]
    have point := (le_div_iff₀ (denominator x member)).mpr product
    linarith only [point]
  have integrated := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (mainContinuous.intervalIntegrable_of_Icc (zero_le_one' ℝ) (μ := volume))
    (capContinuous.intervalIntegrable (μ := volume) _ _) comparable
  have chargeNonzero := (mul_pos chargePositive densityPositive).ne'
  have derivative (x : ℝ) : HasDerivAt
      (fun t : ℝ => -(exp (-charge) * exp (-(charge * density) * t) / (charge * density)))
      (exp (-charge) * exp (-(charge * density) * x)) x := by
    have underlying := ((hasDerivAt_id x).const_mul (-(charge * density))).exp
    have scaled := ((underlying.const_mul (exp (-charge))).div_const (charge * density)).neg
    convert scaled using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp [chargeNonzero]
      <;> ring
  refine integrated.trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative x) (capContinuous.intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, exp_zero]
  ring

#print axioms centralOrdinary_testedPrefix_effectiveSupport
#print axioms centralOrdinary_lastTestedDraw_average

end
end UnifiedSievePilot
