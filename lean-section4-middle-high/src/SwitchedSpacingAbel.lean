import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset Real MeasureTheory

noncomputable section

/-- The actual number of short-window primes below a real endpoint. -/
def switchedSpacingPrimeCount (x : ℝ) : ℝ := ((Icc 0 ⌊x⌋₊).filter Nat.Prime).card

set_option maxHeartbeats 1500000 in
/-- Apply Abel summation to the exact prime endpoint weights arising from
the short residue spacing. The sole subtraction uses the actual prefix
count at the left end of the window. -/
theorem switchedSpacing_primeSum_eq_abel {left upper : ℝ} (leftPositive : 0 < left)
    (ordered : left ≤ upper) :
    (∑ p ∈ (Ioc ⌊left⌋₊ ⌊upper⌋₊).filter Nat.Prime, (√upper / √(p : ℝ) - 1)) =
    (∫ x in left..upper, √upper / (2 * x * √x) * switchedSpacingPrimeCount x) -
      (√upper / √left - 1) * switchedSpacingPrimeCount left := by
  let coefficient (p : ℕ) : ℝ := if p.Prime then 1 else 0
  let weight (x : ℝ) := √upper / √x - 1
  let weightDeriv (x : ℝ) := - (√upper / (2 * x * √x))
  have upperPos : 0 < upper := leftPositive.trans_le ordered
  have derivAt (x : ℝ) (member : x ∈ Set.Icc left upper) : HasDerivAt weight (weightDeriv x) x := by
    have xPos : 0 < x := leftPositive.trans_le member.1
    have rootPos : 0 < √x := Real.sqrt_pos.mpr xPos
    have h := ((hasDerivAt_const x (√upper)).div (Real.hasDerivAt_sqrt xPos.ne') rootPos.ne').sub_const 1
    convert h using 1
    simp only [weightDeriv, zero_mul, zero_sub, Real.sq_sqrt xPos.le]
    field_simp [xPos.ne', rootPos.ne']
    <;> ring
  have cont : ContinuousOn weightDeriv (Set.Icc left upper) := by
    have contDen : Continuous (fun x : ℝ => 2 * x * √x) := by fun_prop
    have denominatorNe (x : ℝ) (member : x ∈ Set.Icc left upper) : 2 * x * √x ≠ 0 := by
      have xPos : 0 < x := leftPositive.trans_le member.1
      exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) xPos) (Real.sqrt_pos.mpr xPos)).ne'
    exact (continuousOn_const.div contDen.continuousOn denominatorNe).neg
  have derivIntegrable : IntegrableOn (deriv weight) (Set.Icc left upper) := by
    apply ContinuousOn.integrableOn_Icc
    exact cont.congr (fun x member => (derivAt x member).deriv)
  have primePrefix (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊, coefficient p) = switchedSpacingPrimeCount x := by
    change (∑ p ∈ Icc 0 ⌊x⌋₊, if p.Prime then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter]
    simp [switchedSpacingPrimeCount]
  have asAbel := sum_mul_eq_sub_sub_integral_mul coefficient (f := weight)
    leftPositive.le ordered (fun t member => (derivAt t member).differentiableAt) derivIntegrable
  simp only [primePrefix] at asAbel
  have weightZero : weight upper = 0 := by
    simp [weight, (Real.sqrt_pos.mpr upperPos).ne']
  have integralReplace : (∫ x in Set.Ioc left upper, deriv weight x * switchedSpacingPrimeCount x) =
      ∫ x in Set.Ioc left upper, weightDeriv x * switchedSpacingPrimeCount x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x member
    change deriv weight x * switchedSpacingPrimeCount x = weightDeriv x * switchedSpacingPrimeCount x
    rw [(derivAt x ⟨member.1.le, member.2⟩).deriv]
  calc
    _ = ∑ p ∈ Ioc ⌊left⌋₊ ⌊upper⌋₊, weight p * coefficient p := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by by_cases hp : p.Prime <;> simp [coefficient, weight, hp]
    _ = _ := by
      rw [asAbel, weightZero, zero_mul, zero_sub, integralReplace, intervalIntegral.integral_of_le ordered]
      simp only [weightDeriv, neg_mul, integral_neg, sub_neg_eq_add, weight]
      ring

#print axioms switchedSpacing_primeSum_eq_abel

end
end UnifiedSievePilot
