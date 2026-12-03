import SprintTailDistributionMarkedFive
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace UnifiedSievePilot

open Real Finset MeasureTheory
open scoped Classical BigOperators

noncomputable section

private theorem centralSingleton_exp_log_derivative {c x : ℝ} (positive : 0 < x) :
    HasDerivAt (fun t => exp (c * log t)) ((c / x) * exp (c * log x)) x := by
  convert ((hasDerivAt_log positive.ne').const_mul c).exp using 1
  rw [div_eq_mul_inv, mul_comm (exp (c * log x))]

private theorem centralSingleton_prime_count_mono : Monotone tailDistributionPrimeCount := by
  intro x y ordered
  unfold tailDistributionPrimeCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p member
  obtain ⟨range, prime⟩ := mem_filter.mp member
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp range).2.trans (Nat.floor_mono ordered)⟩, prime⟩

set_option maxHeartbeats 1400000 in
/-- A linear prefix count across the marked interval yields the weighted
reciprocal sum by Abel summation with exponent two thirds. -/
theorem centralSingleton_outer_prime_sum {left right coefficient : ℝ}
    (leftPositive : 0 < left) (order : left ≤ right) (coefficientNonneg : 0 ≤ coefficient)
    (price : ∀ x ∈ Set.Icc left right, tailDistributionPrimeCount x ≤ coefficient * x) :
    (∑ p ∈ (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime,
      exp (-(2 / 3 : ℝ) * log (p : ℝ))) ≤ 3 * coefficient * exp ((1 / 3) * log right) := by
  let hit (p : ℕ) : ℝ := if p.Prime then 1 else 0
  let weight (x : ℝ) := exp (-(2 / 3 : ℝ) * log x)
  let derivative (x : ℝ) := (-(2 / 3 : ℝ) / x) * weight x
  let kernel (x : ℝ) := ((2 / 3 : ℝ) / x) * weight x
  let upper (x : ℝ) := ((2 / 3 : ℝ) * coefficient) * weight x
  let primitive (x : ℝ) := 2 * coefficient * exp ((1 / 3 : ℝ) * log x)
  have positive (x : ℝ) (hx : x ∈ Set.Icc left right) : 0 < x := leftPositive.trans_le hx.1
  have derivAt (x : ℝ) (hx : x ∈ Set.Icc left right) : HasDerivAt weight (derivative x) x :=
    centralSingleton_exp_log_derivative (positive x hx)
  have weightCont : ContinuousOn weight (Set.Icc left right) :=
    fun x hx => (derivAt x hx).continuousAt.continuousWithinAt
  have derivCont : ContinuousOn derivative (Set.Icc left right) := by
    exact (continuousOn_const.div continuous_id.continuousOn (fun x hx => (positive x hx).ne')).mul weightCont
  have kernelCont : ContinuousOn kernel (Set.Icc left right) := by
    exact (continuousOn_const.div continuous_id.continuousOn (fun x hx => (positive x hx).ne')).mul weightCont
  have upperCont : ContinuousOn upper (Set.Icc left right) := continuousOn_const.mul weightCont
  have derivIntegrable : IntegrableOn (deriv weight) (Set.Icc left right) :=
    (derivCont.congr (fun x hx => (derivAt x hx).deriv)).integrableOn_Icc
  have primePrefix (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊, hit p) = tailDistributionPrimeCount x := by
    unfold hit tailDistributionPrimeCount
    rw [← sum_filter]
    simp
  have abel := sum_mul_eq_sub_sub_integral_mul hit (f := weight) leftPositive.le order
    (fun t member => (derivAt t member).differentiableAt) derivIntegrable
  simp only [primePrefix] at abel
  have replaced : (∫ x in Set.Ioc left right, deriv weight x * tailDistributionPrimeCount x) =
      -(∫ x in left..right, tailDistributionPrimeCount x * kernel x) := by
    rw [intervalIntegral.integral_of_le order, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change deriv weight x * tailDistributionPrimeCount x = -(tailDistributionPrimeCount x * kernel x)
    rw [(derivAt x ⟨hx.1.le, hx.2⟩).deriv]
    unfold derivative kernel
    ring
  have belowIntegrable : IntervalIntegrable (fun t => tailDistributionPrimeCount t * kernel t) volume left right := by
    apply centralSingleton_prime_count_mono.intervalIntegrable.mul_continuousOn
    simpa only [Set.uIcc_of_le order] using kernelCont
  have aboveIntegrable : IntervalIntegrable upper volume left right := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le order] using upperCont
  have integralUpper : (∫ x in left..right, tailDistributionPrimeCount x * kernel x) ≤
      ∫ x in left..right, upper x := by
    apply intervalIntegral.integral_mono_on order belowIntegrable aboveIntegrable
    intro x hx
    have xPos := positive x hx
    refine (mul_le_mul_of_nonneg_right (price x hx) (by unfold kernel weight; positivity)).trans_eq ?_
    unfold kernel upper
    field_simp [xPos.ne'] <;> ring
  have primitiveDerivative (x : ℝ) (hx : x ∈ Set.Icc left right) : HasDerivAt primitive (upper x) x := by
    have xPos := positive x hx
    have expIdentity : exp ((1 / 3 : ℝ) * log x) = x * weight x := by
      rw [show x * weight x = exp (log x) * weight x by rw [exp_log xPos]]
      unfold weight
      rw [← exp_add]
      congr 1
      ring
    convert (centralSingleton_exp_log_derivative (c := 1 / 3) xPos).const_mul (2 * coefficient) using 1
    unfold upper
    rw [expIdentity]
    field_simp [xPos.ne'] <;> ring
  have evaluate : (∫ x in left..right, upper x) = primitive right - primitive left :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => primitiveDerivative x (by simpa only [Set.uIcc_of_le order] using hx)) aboveIntegrable
  have sumEq : (∑ p ∈ (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, weight p) =
      ∑ p ∈ Ioc ⌊left⌋₊ ⌊right⌋₊, weight p * hit p := by
    rw [sum_filter]
    exact sum_congr rfl (fun p _ => by by_cases prime : p.Prime <;> simp [hit, prime])
  have lastTerm := mul_le_mul_of_nonneg_left (price right ⟨order, le_rfl⟩)
    (show 0 ≤ weight right from (exp_pos _).le)
  have headNonneg : 0 ≤ weight left * tailDistributionPrimeCount left := by
    unfold weight tailDistributionPrimeCount
    positivity
  have primitiveNonneg : 0 ≤ primitive left := by unfold primitive; positivity
  have lastIdentity : right * weight right = exp ((1 / 3 : ℝ) * log right) := by
    rw [show right * weight right = exp (log right) * weight right by rw [exp_log (leftPositive.trans_le order)]]
    unfold weight
    rw [← exp_add]
    congr 1
    ring
  change (∑ p ∈ (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, weight p) ≤ _
  rw [sumEq, abel, replaced]
  rw [evaluate] at integralUpper
  have lastBound : weight right * tailDistributionPrimeCount right ≤ coefficient * exp ((1 / 3) * log right) := by
    refine lastTerm.trans_eq ?_
    rw [show weight right * (coefficient * right) = coefficient * (right * weight right) by ring, lastIdentity]
  unfold primitive at integralUpper primitiveNonneg
  linarith only [lastBound, headNonneg, integralUpper, primitiveNonneg]

#print axioms centralSingleton_outer_prime_sum

end
end UnifiedSievePilot
