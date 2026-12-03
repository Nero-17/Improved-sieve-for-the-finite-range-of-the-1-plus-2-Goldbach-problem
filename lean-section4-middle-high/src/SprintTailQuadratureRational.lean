import SprintTailQuadraturePolynomial

namespace UnifiedSievePilot

open Finset Polynomial
open scoped Polynomial

noncomputable def tailListPolynomial (coefficients : List ℚ) : ℚ[X] :=
  coefficients.foldr (fun coefficient remaining => C coefficient + X * remaining) 0

def tailListEvaluate (coefficients : List ℚ) (value : ℚ) : ℚ :=
  coefficients.foldr (fun coefficient remaining => coefficient + value * remaining) 0

theorem tailListPolynomial_evaluate (coefficients : List ℚ) (value : ℚ) :
    (tailListPolynomial coefficients).eval value = tailListEvaluate coefficients value := by
  induction coefficients with
  | nil => simp [tailListPolynomial, tailListEvaluate]
  | cons coefficient rest ih =>
    simpa [tailListPolynomial, tailListEvaluate] using congrArg (fun remaining => coefficient + value * remaining) ih

def tailListAdd : List ℚ → List ℚ → List ℚ
  | [], right => right
  | left, [] => left
  | left :: leftRest, right :: rightRest => (left + right) :: tailListAdd leftRest rightRest

def tailListScale (factor : ℚ) (coefficients : List ℚ) : List ℚ :=
  coefficients.map (factor * ·)

def tailListMultiply : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | coefficient :: rest, right => tailListAdd (tailListScale coefficient right) (0 :: tailListMultiply rest right)

def tailListCompose : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | coefficient :: rest, inner => tailListAdd [coefficient] (tailListMultiply inner (tailListCompose rest inner))

theorem tailListPolynomial_add (left right : List ℚ) :
    tailListPolynomial (tailListAdd left right) = tailListPolynomial left + tailListPolynomial right := by
  induction left generalizing right with
  | nil => simp [tailListAdd, tailListPolynomial]
  | cons lead rest ih =>
    cases right with
    | nil => simp [tailListAdd, tailListPolynomial]
    | cons leadRight restRight =>
      change C (lead + leadRight) + X * tailListPolynomial (tailListAdd rest restRight) =
        C lead + X * tailListPolynomial rest + (C leadRight + X * tailListPolynomial restRight)
      rw [ih, map_add]
      ring

theorem tailListPolynomial_scale (factor : ℚ) (coefficients : List ℚ) :
    tailListPolynomial (tailListScale factor coefficients) = C factor * tailListPolynomial coefficients := by
  induction coefficients with
  | nil => simp [tailListScale, tailListPolynomial]
  | cons lead rest ih =>
    change C (factor * lead) + X * tailListPolynomial (tailListScale factor rest) =
      C factor * (C lead + X * tailListPolynomial rest)
    rw [ih, map_mul]
    ring

theorem tailListPolynomial_multiply (left right : List ℚ) :
    tailListPolynomial (tailListMultiply left right) = tailListPolynomial left * tailListPolynomial right := by
  induction left with
  | nil => simp [tailListMultiply, tailListPolynomial]
  | cons lead rest ih =>
    rw [tailListMultiply, tailListPolynomial_add, tailListPolynomial_scale]
    change C lead * tailListPolynomial right + (C 0 + X * tailListPolynomial (tailListMultiply rest right)) =
      (C lead + X * tailListPolynomial rest) * tailListPolynomial right
    rw [ih, map_zero]
    ring

theorem tailListPolynomial_compose (outer inner : List ℚ) :
    tailListPolynomial (tailListCompose outer inner) =
      (tailListPolynomial outer).comp (tailListPolynomial inner) := by
  induction outer with
  | nil => simp [tailListCompose, tailListPolynomial]
  | cons lead rest ih =>
    rw [tailListCompose, tailListPolynomial_add, tailListPolynomial_multiply, ih]
    change C lead + X * 0 + tailListPolynomial inner * (tailListPolynomial rest).comp (tailListPolynomial inner) =
      (C lead + X * tailListPolynomial rest).comp (tailListPolynomial inner)
    simp [Polynomial.add_comp, Polynomial.mul_comp]

def tailListIntegrateFrom (startingDegree : ℕ) : List ℚ → List ℚ
  | [] => []
  | coefficient :: rest =>
    (coefficient / (startingDegree + 1 : ℕ)) :: tailListIntegrateFrom (startingDegree + 1) rest

def tailListPrimitive (coefficients : List ℚ) : List ℚ :=
  0 :: tailListIntegrateFrom 0 coefficients

private theorem tailListPolynomial_integrate_derivative (startingDegree : ℕ) (coefficients : List ℚ) :
    (X ^ (startingDegree + 1) * tailListPolynomial (tailListIntegrateFrom startingDegree coefficients)).derivative =
      X ^ startingDegree * tailListPolynomial coefficients := by
  induction coefficients generalizing startingDegree with
  | nil => simp [tailListIntegrateFrom, tailListPolynomial]
  | cons lead rest ih =>
    change (X ^ (startingDegree + 1) *
      (C (lead / (startingDegree + 1 : ℕ)) +
        X * tailListPolynomial (tailListIntegrateFrom (startingDegree + 1) rest))).derivative =
          X ^ startingDegree * (C lead + X * tailListPolynomial rest)
    rw [mul_add, ← mul_assoc, ← pow_succ, Polynomial.derivative_add, ih]
    have first : X ^ (startingDegree + 1) * C (lead / (startingDegree + 1 : ℕ)) =
        monomial (startingDegree + 1) (lead / (startingDegree + 1 : ℕ)) := by
      rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
    rw [first, Polynomial.derivative_monomial_succ]
    have cancel : (lead / (startingDegree + 1 : ℕ)) * (startingDegree + 1 : ℕ) = lead := by
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rw [← Nat.cast_succ, cancel, ← Polynomial.C_mul_X_pow_eq_monomial]
    ring

theorem tailListPolynomial_primitive (coefficients : List ℚ) :
    tailListPolynomial (tailListPrimitive coefficients) = tailPolynomialPrimitive (tailListPolynomial coefficients) := by
  have sameDerivative :
      (tailListPolynomial (tailListPrimitive coefficients)).derivative = tailListPolynomial coefficients := by
    simpa [tailListPrimitive, tailListPolynomial] using
      tailListPolynomial_integrate_derivative 0 coefficients
  have constant : (tailListPolynomial (tailListPrimitive coefficients)).eval 0 = 0 := by
    simp [tailListPrimitive, tailListPolynomial]
  have primitiveConstant : (tailPolynomialPrimitive (tailListPolynomial coefficients)).eval 0 = 0 := by
    have casted := tailPolynomialPrimitive_at_zero (tailListPolynomial coefficients)
    rw [← Rat.cast_zero, tailPolynomial_at_rational] at casted
    exact_mod_cast casted
  have derivativeSub : (tailListPolynomial (tailListPrimitive coefficients) -
      tailPolynomialPrimitive (tailListPolynomial coefficients)).derivative = 0 := by
    rw [Polynomial.derivative_sub, sameDerivative, tailPolynomialPrimitive_derivative, sub_self]
  have onlyConstant := Polynomial.eq_C_of_derivative_eq_zero derivativeSub
  have evaluated := congrArg (fun polynomial : ℚ[X] => polynomial.eval 0) onlyConstant
  apply sub_eq_zero.mp
  rw [onlyConstant]
  simpa [constant, primitiveConstant] using (congrArg (fun value : ℚ => C value) evaluated).symm

#print axioms tailListPolynomial_primitive

end UnifiedSievePilot
