import ChenSections.GRHHypotheses
import ChenSections.UpperErrorTernary.ZeroCount
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

namespace ChenSections.UpperBranchEulerAtOne
open Complex Metric Set TernaryGoldbach.Explicit

/-- On the zero-free open disc of radius 3/2 about 2, a normalized analytic
logarithm has derivative bounded at 1 by forty times its real-part bound. -/
private theorem logarithmic_derivative {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ z ∈ ball (2:ℂ) (3/2), f z ≠ 0) {A : ℝ} (hA : 0 < A)
    (hmax : ∀ z ∈ ball (2:ℂ) (3/2), ‖f z‖ ≤ ‖f 2‖ * Real.exp A) :
    ‖logDeriv f 1‖ ≤ 40*A := by
  have hqd : DifferentiableOn ℂ (fun w => deriv f w / f w) (ball (2:ℂ) (3/2)) := by
    intro w hw
    exact ((hf.analyticAt w).deriv.differentiableAt.div (hf w) (hn w hw)).differentiableWithinAt
  obtain ⟨H,hHc,hH⟩ := hqd.isExactOn_ball.with_val_at 2 0
  have hExp (w : ℂ) (hw : w ∈ ball (2:ℂ) (3/2)) : f w = f 2 * Complex.exp (H w) := by
    have hE (v : ℂ) (hv : v ∈ ball (2:ℂ) (3/2)) :
        HasDerivAt (fun u => f u * Complex.exp (-H u)) 0 v := by
      refine ((hf v).hasDerivAt.mul (hH v hv).neg.cexp).congr_deriv ?_
      have hfv := hn v hv
      field_simp
      ring
    have h := isOpen_ball.is_const_of_deriv_eq_zero
      (isPreconnected_ball : IsPreconnected (ball (2:ℂ) (3/2)))
      (f := fun v => f v * Complex.exp (-H v))
      (fun v hv => (hE v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hE v hv).deriv) hw (mem_ball_self (by norm_num))
    simp only [hHc,neg_zero,Complex.exp_zero,mul_one] at h
    calc f w = f w * Complex.exp (-H w) * Complex.exp (H w) := by
          rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
      _ = f 2 * Complex.exp (H w) := by rw [h]
  have hRe (w : ℂ) (hw : w ∈ ball (2:ℂ) (3/2)) : (H w).re ≤ A := by
    have h := hmax w hw
    rw [hExp w hw,norm_mul,Complex.norm_exp] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h
      (norm_pos_iff.mpr (hn 2 (mem_ball_self (by norm_num)))))
  have hshift (v : ℂ) (hv : v ∈ ball (0:ℂ) (3/2)) : 2+v ∈ ball (2:ℂ) (3/2) := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hv
  have hd : DifferentiableOn ℂ (fun v => H (2+v)) (ball (0:ℂ) (3/2)) := by
    intro v hv
    exact ((hH _ (hshift v hv)).differentiableAt.comp v
      ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt
  have hMaps : MapsTo (fun v => H (2+v)) (ball (0:ℂ) (3/2)) {w | w.re ≤ A} :=
    fun v hv => hRe _ (hshift v hv)
  have hBC (w : ℂ) (hw : dist w 2 ≤ 5/4) : ‖H w‖ ≤ 10*A := by
    rw [dist_eq_norm] at hw
    have hmem : w-2 ∈ ball (0:ℂ) (3/2) := by rw [mem_ball,dist_zero_right]; linarith
    have h := Complex.borelCaratheodory_zero hA hd hMaps (by norm_num) hmem (by simpa using hHc)
    simp only [add_sub_cancel] at h
    apply h.trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hw hA.le]
  have hdist (w : ℂ) : dist w 2 ≤ dist w 1 + 1 := by
    have hd : dist (1:ℂ) 2 = 1 := by norm_num [dist_eq_norm]
    simpa only [hd] using (dist_triangle w (1:ℂ) 2)
  have hd1 : ‖deriv H 1‖ ≤ (10*A)/(1/4) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 1 (by norm_num : (1/4:ℝ) ≠ 0)]
      intro w hw
      apply (hH w ?_).differentiableAt.differentiableWithinAt
      rw [mem_closedBall] at hw
      rw [mem_ball]
      linarith [hdist w]
    · intro w hw
      apply hBC
      rw [mem_sphere] at hw
      linarith [hdist w]
  have hm : (1:ℂ) ∈ ball 2 (3/2) := by norm_num [mem_ball, dist_eq_norm]
  rw [logDeriv_apply,← (hH 1 hm).deriv]
  linarith only [hd1]

/-- A fully quantitative GRH bound at 1 for a primitive nonprincipal
Dirichlet L-function, valid already at conductor three. -/
theorem norm_logDeriv_one [ChenSections.GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 3 ≤ q) (hχ : χ.IsPrimitive) (hn : χ ≠ 1) :
    ‖logDeriv χ.LFunction 1‖ ≤ 100*(1+Real.log q) := by
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hre (z : ℂ) (hz : z ∈ ball (2:ℂ) (3/2)) : 1/2 < z.re := by
    rw [mem_ball,dist_eq_norm] at hz
    have hr := (neg_abs_le (z-2).re).trans' (neg_le_neg (Complex.abs_re_le_norm (z-2)))
    simp only [sub_re,re_ofNat] at hr
    linarith
  have hzero (z : ℂ) (hz : z ∈ ball (2:ℂ) (3/2)) : χ.LFunction z ≠ 0 := by
    by_cases h : 1 ≤ z.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hn) h
    · intro h0
      have := ChenSections.GeneralizedRiemannHypothesis.primitive_zero_on_line q χ hχ z (by linarith [hre z hz]) (lt_of_not_ge h) h0
      linarith [hre z hz]
  have hcenter : 1/3 ≤ ‖χ.LFunction 2‖ := by
    have := norm_LFunction_two_ge χ (s:=2) (by norm_num)
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hcap (z : ℂ) (hz : z ∈ ball (2:ℂ) (3/2)) :
      ‖χ.LFunction z‖ ≤ ‖χ.LFunction 2‖ * Real.exp (Real.log (32*(q:ℝ))) := by
    have hpos := hre z hz
    have hnorm := norm_add_le (z-2) (2:ℂ)
    rw [mem_ball,dist_eq_norm] at hz
    simp only [sub_add_cancel,norm_ofNat] at hnorm
    rw [Real.exp_log (by positivity)]
    apply (norm_LFunction_le hn (by linarith : 0 < z.re)).trans
    apply le_trans (b := 7*((q:ℝ)+1))
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show ‖z‖≤7/2 by linarith)
        (show 0≤(q:ℝ)+1 by positivity),mul_le_mul_of_nonneg_left hpos.le
          (show 0≤7*((q:ℝ)+1) by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_right hcenter hq0.le]
  have hA : 0 < Real.log (32*(q:ℝ)) := Real.log_pos (by linarith)
  apply (logarithmic_derivative (DirichletCharacter.differentiable_LFunction hn) hzero hA hcap).trans
  rw [Real.log_mul (by norm_num) hq0.ne',
    show (32:ℝ)=2^5 by norm_num, Real.log_pow]
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤q by linarith)
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

end ChenSections.UpperBranchEulerAtOne
