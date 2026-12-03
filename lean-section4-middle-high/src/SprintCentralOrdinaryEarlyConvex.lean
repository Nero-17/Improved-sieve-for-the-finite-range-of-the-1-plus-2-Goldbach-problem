import SprintCentralOrdinaryGroupKernels

namespace UnifiedSievePilot

open Set Real

theorem centralEarly_convex_mul_antitone {domain : Set ℝ} {first second : ℝ → ℝ}
    (firstConvex : ConvexOn ℝ domain first) (secondConvex : ConvexOn ℝ domain second)
    (firstAntitone : AntitoneOn first domain) (secondAntitone : AntitoneOn second domain)
    (firstNN : ∀ x ∈ domain, 0 ≤ first x) (secondNN : ∀ x ∈ domain, 0 ≤ second x) :
    ConvexOn ℝ domain (fun x => first x * second x) := by
  refine ⟨firstConvex.1, ?_⟩
  intro x hx y hy a b aNN bNN weights
  have blend : a • x + b • y ∈ domain := firstConvex.1 hx hy aNN bNN weights
  have one := firstConvex.2 hx hy aNN bNN weights
  have two := secondConvex.2 hx hy aNN bNN weights
  simp only [smul_eq_mul] at one two ⊢
  have firstAverageNN : 0 ≤ a * first x + b * first y :=
    add_nonneg (mul_nonneg aNN (firstNN x hx)) (mul_nonneg bNN (firstNN y hy))
  have blendNN : 0 ≤ second (a * x + b * y) := by
    simpa only [smul_eq_mul] using secondNN _ blend
  have cross : 0 ≤ (first x - first y) * (second x - second y) := by
    rcases le_total x y with order | order
    · exact mul_nonneg (sub_nonneg.mpr (firstAntitone hx hy order))
        (sub_nonneg.mpr (secondAntitone hx hy order))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (firstAntitone hy hx order))
        (sub_nonpos.mpr (secondAntitone hy hx order))
  have difference :
      a * (first x * second x) + b * (first y * second y) -
        (a * first x + b * first y) * (a * second x + b * second y) =
        a * b * ((first x - first y) * (second x - second y)) := by
    linear_combination -(a * first x * second x + b * first y * second y) * weights
  exact (mul_le_mul one two blendNN firstAverageNN).trans
    (sub_nonneg.mp (difference ▸ mul_nonneg (mul_nonneg aNN bNN) cross))

theorem centralEarly_inverse_convex :
    ConvexOn ℝ (Icc (90 : ℝ) 108) (fun length => 90 / length) := by
  have inverse := centralOrdinary_inverseGap_convex
    (left := (-108 : ℝ)) (right := -90) (location := 0) (by norm_num)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNN bNN weights
  have xMem : -x ∈ Icc (-108 : ℝ) (-90) := ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have yMem : -y ∈ Icc (-108 : ℝ) (-90) := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have bound := inverse.2 xMem yMem aNN bNN weights
  simp only [smul_eq_mul, mul_neg, ← neg_add, zero_sub, neg_neg] at bound ⊢
  have multiplied := mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 90)
  convert multiplied using 1 <;> ring

theorem centralEarly_inverse_antitone :
    AntitoneOn (fun length : ℝ => 90 / length) (Icc (90 : ℝ) 108) := by
  intro x hx y _ order
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hx.1]) order

theorem centralEarly_exponential_convex {rate : ℝ} :
    ConvexOn ℝ (Icc (90 : ℝ) 108) (fun length => exp (-rate * (length - 90))) := by
  let value : ℝ → ℝ := fun length => exp (-rate * (length - 90))
  have first (length : ℝ) : HasDerivAt value (-rate * value length) length := by
    have affine : HasDerivAt (fun x : ℝ => -rate * (x - 90)) (-rate) length := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id length).sub_const 90).const_mul (-rate)
    simpa only [value, Function.comp_def, mul_comm] using (Real.hasDerivAt_exp _).comp length affine
  have second (length : ℝ) : HasDerivAt (deriv value) (rate^2 * value length) length := by
    rw [show deriv value = fun x => -rate * value x from funext (fun x => (first x).deriv)]
    convert (first length).const_mul (-rate) using 1
    ring
  change ConvexOn ℝ (Icc (90 : ℝ) 108) value
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact fun x _ => (first x).continuousAt.continuousWithinAt
  · exact fun x _ => (first x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (second x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv value) x
    rw [(second x).deriv]
    exact mul_nonneg (sq_nonneg rate) (exp_pos _).le

theorem centralEarly_exponential_antitone {rate : ℝ} (nonnegative : 0 ≤ rate) :
    AntitoneOn (fun length : ℝ => exp (-rate * (length - 90))) (Icc (90 : ℝ) 108) := by
  intro x _ y _ compare
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (sub_le_sub_right compare _) (neg_nonpos.mpr nonnegative)

theorem centralEarly_singleDecay_convex {rate : ℝ} (nonnegative : 0 ≤ rate) :
    ConvexOn ℝ (Icc (90 : ℝ) 108)
      (fun length => (90 / length)^3 * exp (-rate * (length - 90))) := by
  let inverse : ℝ → ℝ := fun length => 90 / length
  have positive : ∀ length ∈ Icc (90 : ℝ) 108, 0 ≤ inverse length :=
    fun length member => div_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 90).trans member.1)
  have squareConvex := centralEarly_convex_mul_antitone centralEarly_inverse_convex
    centralEarly_inverse_convex centralEarly_inverse_antitone centralEarly_inverse_antitone positive positive
  have squareAntitone : AntitoneOn (fun length => inverse length * inverse length) (Icc (90 : ℝ) 108) := by
    intro x hx y hy compare
    have inverseLe := centralEarly_inverse_antitone hx hy compare
    exact mul_le_mul inverseLe inverseLe (positive y hy) (positive x hx)
  have squareNN : ∀ length ∈ Icc (90 : ℝ) 108, 0 ≤ inverse length * inverse length :=
    fun _ _ => mul_self_nonneg _
  have cubeConvex := centralEarly_convex_mul_antitone squareConvex centralEarly_inverse_convex
    squareAntitone centralEarly_inverse_antitone squareNN positive
  have cubeAntitone : AntitoneOn (fun length => inverse length * inverse length * inverse length)
      (Icc (90 : ℝ) 108) := by
    intro x hx y hy compare
    exact mul_le_mul (squareAntitone hx hy compare) (centralEarly_inverse_antitone hx hy compare)
      (positive y hy) (squareNN x hx)
  have cubeNN : ∀ length ∈ Icc (90 : ℝ) 108, 0 ≤ inverse length * inverse length * inverse length :=
    fun x hx => mul_nonneg (squareNN x hx) (positive x hx)
  simpa only [inverse, pow_succ, pow_zero, one_mul] using centralEarly_convex_mul_antitone cubeConvex
    centralEarly_exponential_convex cubeAntitone (centralEarly_exponential_antitone nonnegative) cubeNN
    (fun x _ => (exp_pos (-rate * (x - 90))).le)

#print axioms centralEarly_singleDecay_convex

end UnifiedSievePilot
