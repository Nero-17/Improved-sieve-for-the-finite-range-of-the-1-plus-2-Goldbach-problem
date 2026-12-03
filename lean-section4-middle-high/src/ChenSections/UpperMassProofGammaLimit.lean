import ChenSections.UpperMassProofGammaInterval
import Zeta23.GammaFacts.StirlingVert

namespace ChenSections.GammaEstimate
noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology

theorem trapezoid_log {w : ℂ} (hw : 0 < w.re) :
    trapezoidError w = (1/w + 1/(w+1))/2 - (Complex.log (w+1) - Complex.log w) := by
  have hf : IntervalIntegrable (fun t : ℝ => (1-(t:ℂ))/w) volume 0 1 :=
    (show Continuous (fun t : ℝ => (1-(t:ℂ))/w) by fun_prop).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun t : ℝ => (t:ℂ)/(w+1)) volume 0 1 :=
    (show Continuous (fun t : ℝ => (t:ℂ)/(w+1)) by fun_prop).intervalIntegrable _ _
  have hi : IntervalIntegrable (fun t : ℝ => 1/(w+t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    apply continuousOn_const.div (by fun_prop)
    intro t ht h
    have ht' : 0 < (w+(t:ℂ)).re := by simp; linarith [ht.1]
    simp [h] at ht'
  have hR : (∫ t in (0:ℝ)..1, (t:ℂ)) = (1/2:ℂ) := by
    rw [intervalIntegral.integral_ofReal,integral_id]
    norm_num
  have hL : (∫ t in (0:ℝ)..1, 1-(t:ℂ)) = (1/2:ℂ) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ => (t:ℂ)) from Complex.continuous_ofReal).intervalIntegrable _ _),
      intervalIntegral.integral_const,hR]
    norm_num
  have hlog := Zeta23.StirlingVert.integral_inv_add_eq_log_sub hw (m:=0) (by norm_num)
  have hinv : (∫ t in (0:ℝ)..1, 1/(w+(t:ℂ))) = Complex.log (w+1)-Complex.log w := by
    simpa only [add_zero,zero_add,Complex.ofReal_zero,Complex.ofReal_one,one_div,add_comm] using hlog
  unfold trapezoidError
  rw [intervalIntegral.integral_congr (show ∀ t ∈ uIcc (0:ℝ) 1, interpolationError w t =
      (1-(t:ℂ))/w + (t:ℂ)/(w+1) - 1/(w+t) from fun t ht => (interpolation_identity hw
        (by rw [uIcc_of_le (by norm_num)] at ht; exact ht.1)).symm),
    intervalIntegral.integral_sub (hf.add hg) hi, intervalIntegral.integral_add hf hg,
    intervalIntegral.integral_div, intervalIntegral.integral_div,hL,hR,hinv]
  ring

private theorem telescope {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), trapezoidError (w+n) =
      (∑ n ∈ Finset.range N, 1/(w+n+1)) + 1/(2*w) + 1/(2*((N:ℂ)+1+w)) -
      Complex.log ((N:ℂ)+1+w) + Complex.log w := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero,zero_add,Finset.sum_range_zero,Finset.sum_range_one,add_zero,
      trapezoid_log hw]
    rw [add_comm (1:ℂ) w]
    simp only [one_div,mul_inv_rev]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N+1),ih,Finset.sum_range_succ _ N, Nat.cast_succ]
    rw [trapezoid_log (w:=w+((N:ℂ)+1)) (by simp; linarith [Nat.cast_nonneg (α:=ℝ) N])]
    rw [show w+((N:ℂ)+1) = (N:ℂ)+1+w by ring,
      show (N:ℂ)+1+w+1 = (N:ℂ)+1+1+w by ring,
      show w+(N:ℂ)+1 = (N:ℂ)+1+w by ring]
    simp only [one_div,mul_inv_rev]; ring

theorem partialError_tendsto {w : ℂ} (hw : 0 < w.re) (hm : w ∈ Complex.integerComplement) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1), trapezoidError (w+n)) atTop
      (𝓝 (Complex.log w - Complex.digamma w - 1/(2*w))) := by
  have hH := Zeta23.StirlingVert.tendsto_harmonic_sub_clog hw
  have hD := (Zeta23.DigammaSeries.hasSum_digamma_series hm).tendsto_sum_nat
  have hI := (Zeta23.StirlingVert.tendsto_inv_natp1 hw).const_mul (1/2:ℂ)
  have h := (((hH.sub hD).add_const (1/(2*w))).add hI).add_const (Complex.log w)
  convert h using 1
  · funext N
    rw [telescope hw N,Finset.sum_sub_distrib]
    simp only [one_div,mul_inv_rev]; ring
  · congr 1
    simp only [one_div,mul_inv_rev]; ring

private theorem finiteNormError {w : ℂ} (hw : 0 < w.re) (M : ℕ) :
    ‖∑ n ∈ Finset.range M, trapezoidError (w+n)‖ ≤ (1/w.re^2 - 1/(w.re+M)^2)/12 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h := norm_trapezoidError_le (w:=w+M) (by simp; linarith [Nat.cast_nonneg (α:=ℝ) M])
    simp only [Complex.add_re,Complex.natCast_re] at h
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    exact (norm_add_le _ _).trans (by linarith)

theorem digamma_error_bound {w : ℂ} (hw : 0 < w.re) (hm : w ∈ Complex.integerComplement) :
    ‖Complex.log w - Complex.digamma w - 1/(2*w)‖ ≤ 1/(12*w.re^2) := by
  apply le_of_tendsto (partialError_tendsto hw hm).norm
  exact Filter.Eventually.of_forall fun N => (finiteNormError hw (N+1)).trans (by
    have h : 0 ≤ 1/(w.re+(N+1:ℕ))^2 := by positivity
    rw [show 1/(12*w.re^2) = (1/w.re^2)/12 by ring]
    linarith)

theorem real_digamma_le {a : ℝ} (ha : 0 < a) (hm : (a:ℂ) ∈ Complex.integerComplement) :
    (Complex.digamma (a:ℂ)).re ≤ Real.log a - 1/(2*a) := by
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (partialError_tendsto (w:=a) ha hm)
  have hnn : 0 ≤ (Complex.log (a:ℂ) - Complex.digamma (a:ℂ) - 1/(2*(a:ℂ))).re := by
    apply ge_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro N
    simp only [Function.comp_apply,Complex.re_sum]
    apply Finset.sum_nonneg
    intro n _
    have h := trapezoid_real_nonneg (show 0<a+n by positivity)
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast] using h
  have hcast : 1/(2*(a:ℂ)) = ((1/(2*a):ℝ):ℂ) := by push_cast; rfl
  rw [hcast,Complex.sub_re,Complex.sub_re,Complex.ofReal_re, Complex.log_re,
    Complex.norm_real, Real.norm_eq_abs,abs_of_pos ha] at hnn
  linarith

end
end ChenSections.GammaEstimate
