import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset MeasureTheory Polynomial
open scoped Polynomial

noncomputable section

/-- Exact rational primitive, with constant term zero. -/
def tailPolynomialPrimitive (polynomial : ℚ[X]) : ℚ[X] :=
  ∑ degree ∈ polynomial.support, monomial (degree + 1) (polynomial.coeff degree / (degree + 1 : ℕ))

@[simp] theorem tailPolynomialPrimitive_derivative (polynomial : ℚ[X]) :
    (tailPolynomialPrimitive polynomial).derivative = polynomial := by
  unfold tailPolynomialPrimitive
  rw [Polynomial.derivative_sum]
  calc
    _ = ∑ degree ∈ polynomial.support, monomial degree (polynomial.coeff degree) := by
      apply sum_congr rfl
      intro degree _
      rw [Polynomial.derivative_monomial_succ]
      congr 1
      have nonzero : ((degree + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp
      <;> push_cast
      <;> ring
    _ = _ := polynomial.as_sum_support.symm

@[simp] theorem tailPolynomialPrimitive_at_zero (polynomial : ℚ[X]) :
    aeval (0 : ℝ) (tailPolynomialPrimitive polynomial) = 0 := by
  simp [tailPolynomialPrimitive, Polynomial.aeval_monomial]

theorem tailPolynomialPrimitive_integral (polynomial : ℚ[X]) (width : ℝ) :
    (∫ value in 0..width, aeval value polynomial) = aeval width (tailPolynomialPrimitive polynomial) := by
  have derivative (value : ℝ) :
      HasDerivAt (fun value => aeval value (tailPolynomialPrimitive polynomial)) (aeval value polynomial) value := by
    simpa only [tailPolynomialPrimitive_derivative] using
      (tailPolynomialPrimitive polynomial).hasDerivAt_aeval value
  have integrable : IntervalIntegrable (fun value : ℝ => aeval value polynomial) volume 0 width :=
    polynomial.continuous_aeval.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun value _ => derivative value) integrable,
    tailPolynomialPrimitive_at_zero, sub_zero]

theorem tailPolynomial_at_rational (polynomial : ℚ[X]) (value : ℚ) :
    aeval (value : ℝ) polynomial = ((polynomial.eval value : ℚ) : ℝ) := by
  induction polynomial using Polynomial.induction_on' with
  | add left right leftEq rightEq => simp [leftEq, rightEq]
  | monomial degree coefficient => simp [Polynomial.aeval_monomial]

/-- Even geometric truncation of a reciprocal, written over the rationals. -/
def tailReciprocalApprox (center offset orientation : ℚ) : ℚ[X] :=
  ∑ degree ∈ range 16, C ((-orientation) ^ degree / offset ^ (degree + 1)) * (X - C center) ^ degree

def tailQuadratureLog : ℚ[X] :=
  tailPolynomialPrimitive (tailReciprocalApprox (8/15) (23/15) 1)

def tailQuadratureQuadratic : ℚ[X] :=
  tailPolynomialPrimitive (tailQuadratureLog * tailReciprocalApprox (8/15) (38/15) 1)

def tailQuadratureCubic : ℚ[X] :=
  tailPolynomialPrimitive (tailQuadratureQuadratic * tailReciprocalApprox (8/15) (53/15) 1)

def tailQuadratureMarked : ℚ[X] :=
  tailPolynomialPrimitive ((1 + tailQuadratureQuadratic.comp (C (16/15) - X)) *
    tailReciprocalApprox (8/15) (23/15) 1 * tailReciprocalApprox (8/15) (53/15) (-1))

#print axioms tailPolynomialPrimitive_integral

end

end UnifiedSievePilot
