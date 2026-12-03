import SprintTailQuadratureRational

namespace UnifiedSievePilot

open Finset Polynomial
open scoped Polynomial

def tailListGeometric (ratio : List ℚ) : ℕ → List ℚ
  | 0 => []
  | count + 1 => tailListAdd [1] (tailListMultiply ratio (tailListGeometric ratio count))

theorem tailListPolynomial_geometric (ratio : List ℚ) (count : ℕ) :
    tailListPolynomial (tailListGeometric ratio count) =
      ∑ degree ∈ range count, (tailListPolynomial ratio) ^ degree := by
  induction count with
  | zero => simp [tailListGeometric, tailListPolynomial]
  | succ count ih =>
    rw [tailListGeometric, tailListPolynomial_add, tailListPolynomial_multiply, ih, sum_range_succ']
    simp only [tailListPolynomial, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, map_one, pow_zero]
    rw [mul_sum, add_comm]
    exact congrArg (fun sum : ℚ[X] => sum + 1) (sum_congr rfl (fun degree _ => (pow_succ' _ degree).symm))

def tailListReciprocal (offset orientation : ℚ) : List ℚ :=
  tailListScale (1 / offset) (tailListGeometric [orientation * (8 / 15) / offset, -orientation / offset] 16)

theorem tailListPolynomial_reciprocal (offset orientation : ℚ) (nonzero : offset ≠ 0) :
    tailListPolynomial (tailListReciprocal offset orientation) =
      tailReciprocalApprox (8 / 15) offset orientation := by
  unfold tailListReciprocal tailReciprocalApprox
  rw [tailListPolynomial_scale, tailListPolynomial_geometric, mul_sum]
  have affine : tailListPolynomial [orientation * (8 / 15) / offset, -orientation / offset] =
      C (-orientation / offset) * (X - C (8 / 15)) := by
    have constant : orientation * (8 / 15) / offset = -((-orientation / offset) * (8 / 15)) := by ring
    calc
      _ = C (orientation * (8 / 15) / offset) + X * C (-orientation / offset) := by
        simp [tailListPolynomial]
      _ = _ := by
        rw [constant, map_neg, map_mul]
        ring
  apply sum_congr rfl
  intro degree _
  rw [affine, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
  have scalar : (1 / offset) * (-orientation / offset)^degree =
      (-orientation)^degree / offset^(degree + 1) := by
    rw [div_pow, pow_succ]
    field_simp
  rw [scalar]

def tailListQuadratureLog : List ℚ := tailListPrimitive (tailListReciprocal (23 / 15) 1)

def tailListQuadratureQuadratic : List ℚ :=
  tailListPrimitive (tailListMultiply tailListQuadratureLog (tailListReciprocal (38 / 15) 1))

def tailListQuadratureCubic : List ℚ :=
  tailListPrimitive (tailListMultiply tailListQuadratureQuadratic (tailListReciprocal (53 / 15) 1))

def tailListQuadratureMarked : List ℚ :=
  tailListPrimitive (tailListMultiply
    (tailListMultiply (tailListAdd [1] (tailListCompose tailListQuadratureQuadratic [16 / 15, -1]))
      (tailListReciprocal (23 / 15) 1)) (tailListReciprocal (53 / 15) (-1)))

private theorem tailListQuadratureLog_correct : tailListPolynomial tailListQuadratureLog = tailQuadratureLog := by
  rw [tailListQuadratureLog, tailListPolynomial_primitive, tailListPolynomial_reciprocal _ _ (by norm_num)]
  rfl

private theorem tailListQuadratureQuadratic_correct :
    tailListPolynomial tailListQuadratureQuadratic = tailQuadratureQuadratic := by
  rw [tailListQuadratureQuadratic, tailListPolynomial_primitive, tailListPolynomial_multiply,
    tailListQuadratureLog_correct, tailListPolynomial_reciprocal _ _ (by norm_num)]
  rfl

private theorem tailListQuadratureCubic_correct :
    tailListPolynomial tailListQuadratureCubic = tailQuadratureCubic := by
  rw [tailListQuadratureCubic, tailListPolynomial_primitive, tailListPolynomial_multiply,
    tailListQuadratureQuadratic_correct, tailListPolynomial_reciprocal _ _ (by norm_num)]
  rfl

private theorem tailListQuadratureMarked_correct :
    tailListPolynomial tailListQuadratureMarked = tailQuadratureMarked := by
  rw [tailListQuadratureMarked, tailListPolynomial_primitive]
  simp only [tailListPolynomial_multiply, tailListPolynomial_add, tailListPolynomial_compose,
    tailListQuadratureQuadratic_correct]
  rw [tailListPolynomial_reciprocal _ _ (by norm_num), tailListPolynomial_reciprocal _ _ (by norm_num)]
  have shifted : tailListPolynomial [16 / 15, -1] = C (16 / 15) - X := by
    simp [tailListPolynomial, sub_eq_add_neg]
  rw [shifted]
  simp [tailListPolynomial, tailQuadratureMarked]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem tailQuadratureCubic_rational :
    (1744781 : ℚ) / 100000000 ≤ tailQuadratureCubic.eval (16 / 15) := by
  rw [← tailListQuadratureCubic_correct, tailListPolynomial_evaluate]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem tailQuadratureMarked_rational :
    tailQuadratureMarked.eval (16 / 15) ≤ (21709336 : ℚ) / 100000000 := by
  rw [← tailListQuadratureMarked_correct, tailListPolynomial_evaluate]
  decide +kernel

#print axioms tailQuadratureCubic_rational
#print axioms tailQuadratureMarked_rational

end UnifiedSievePilot
