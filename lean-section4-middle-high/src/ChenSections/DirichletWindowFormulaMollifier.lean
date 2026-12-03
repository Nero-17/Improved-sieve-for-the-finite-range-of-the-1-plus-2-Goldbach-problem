import Zeta23.ThmE.MainChi
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

namespace ChenSections.DirichletWindowFormula

open Complex Filter MeasureTheory ContinuousLinearMap Set Function Zeta23
open scoped Topology Convolution Pointwise FourierTransform
noncomputable section

def bump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(1/((n:ℝ)+1))/2, 1/((n:ℝ)+1), by positivity,
    half_lt_self (by positivity)⟩

def smooth (k : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  (bump n).normed volume ⋆[lsmul ℝ ℝ,volume] k

def bumpComplex (n : ℕ) (u : ℝ) : ℂ := (bump n).normed volume u

theorem smooth_contDiff {k : ℝ → ℂ} (hk : Continuous k) (n : ℕ) :
    ContDiff ℝ 2 (smooth k n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _
    (bump n).contDiff_normed hk.locallyIntegrable

theorem smooth_compact {k : ℝ → ℂ} (hk : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (smooth k n) := HasCompactSupport.convolution _ (bump n).hasCompactSupport_normed hk

theorem smooth_tendsto {k : ℝ → ℂ} (hk : Continuous k) (u : ℝ) :
    Tendsto (fun n => smooth k n u) atTop (𝓝 (k u)) := by
  apply ContDiffBump.convolution_tendsto_right_of_continuous _ hk
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem smooth_support {k : ℝ → ℂ} {R : ℝ} (hk : ∀ u, k u ≠ 0 → |u| ≤ R)
    (n : ℕ) (u : ℝ) (hu : smooth k n u ≠ 0) : |u| ≤ R+1 := by
  have hm := support_convolution_subset_swap (lsmul ℝ ℝ) (μ:=volume)
    (f:=(bump n).normed volume) (g:=k) hu
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hm
  rw [ContDiffBump.support_normed_eq] at hb
  have hh : |b| < (bump n).rOut := by simpa [Metric.mem_ball,Real.dist_eq] using hb
  have hn : (bump n).rOut ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact (abs_add_le a b).trans (add_le_add (hk a ha) (hh.le.trans hn))

theorem smooth_transform {k : ℝ → ℂ} (hk : Integrable k) (n : ℕ) (t : ℝ) :
    paperFT (smooth k n) t = paperFT (bumpComplex n) t * paperFT k t := by
  have hi : Integrable (bumpComplex n) :=
    Complex.ofRealCLM.integrable_comp ((bump n).continuous_normed.integrable_of_hasCompactSupport
      (bump n).hasCompactSupport_normed)
  have he : smooth k n = (bumpComplex n ⋆[mul ℂ ℂ,volume] k) := by
    funext y
    unfold smooth convolution
    congr 1
  rw [he,Zeta23.EF.paperFT_ofReal_eq_fourier,Zeta23.EF.paperFT_ofReal_eq_fourier,
    Zeta23.EF.paperFT_ofReal_eq_fourier,Real.fourier_mul_convolution_eq hi hk]

theorem bump_transform_le_one (n : ℕ) (t : ℝ) : ‖paperFT (bumpComplex n) t‖ ≤ 1 := by
  unfold paperFT
  apply (norm_integral_le_integral_norm _).trans_eq
  have he (u : ℝ) : ‖bumpComplex n u * Complex.exp (I*(t:ℂ)*(u:ℂ))‖ =
      (bump n).normed volume u := by
    rw [norm_mul,Complex.norm_exp]
    simp [bumpComplex,Complex.mul_re,Complex.mul_im,abs_of_nonneg ((bump n).nonneg_normed (μ:=volume) u)]
  simp_rw [he]
  exact (bump n).integral_normed

theorem bump_transform_tendsto (t : ℝ) :
    Tendsto (fun n => paperFT (bumpComplex n) t) atTop (𝓝 1) := by
  let g := fun y : ℝ => Complex.exp (-I*(t:ℂ)*(y:ℂ))
  have hc : Continuous g := by unfold g; fun_prop
  have ht := smooth_tendsto hc 0
  have he (n : ℕ) : smooth g n 0 = paperFT (bumpComplex n) t := by
    unfold smooth convolution paperFT
    congr 1
    funext u
    simp [g,bumpComplex,Complex.real_smul]
  simpa only [he,g,Complex.ofReal_zero,mul_zero,Complex.exp_zero] using ht

theorem smooth_transform_tendsto {k : ℝ → ℂ} (hk : Integrable k) (t : ℝ) :
    Tendsto (fun n => paperFT (smooth k n) t) atTop (𝓝 (paperFT k t)) := by
  simp_rw [smooth_transform hk]
  simpa only [one_mul] using (bump_transform_tendsto t).mul_const (paperFT k t)

end
end ChenSections.DirichletWindowFormula
