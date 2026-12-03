import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

namespace ChenSections.UpperSupportProof

open Filter ZetaAsymptotics
open scoped Topology
noncomputable section

/-- The integrated Perron integrand with its original meromorphic factors. -/
def zetaPerronIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * (x:ℂ)^(s+1) / (s*(s+1))

theorem zeta_logDeriv_residue_one :
    Tendsto (fun s : ℂ => (s-1)*(-logDeriv riemannZeta s)) (𝓝[≠] 1) (𝓝 1) := by
  have hc : ContinuousAt (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s) 1 := by
    exact differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
      differentiable_riemannZeta₁.continuous.continuousAt (by simp)
  have ht : Tendsto (fun s : ℂ => 1 - (s-1)*(deriv riemannZeta₁ s / riemannZeta₁ s))
      (𝓝[≠] 1) (𝓝 1) := by
    have hcontinuous : ContinuousAt
        (fun s : ℂ => 1 - (s-1)*(deriv riemannZeta₁ s / riemannZeta₁ s)) 1 :=
      continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hc)
    simpa only [sub_self,zero_mul,sub_zero] using
      hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add,
    self_mem_nhdsWithin (s:=({1}ᶜ : Set ℂ)) (a:=1)] with s hs hne
  change s ≠ 1 at hne
  rw [logDeriv_apply,hs]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- Simple-pole residue at one as the limit of the punctured product. -/
theorem zetaPerron_residue_one (x : ℝ) (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s-1)*zetaPerronIntegrand x s) (𝓝[≠] 1) (𝓝 ((x:ℂ)^2/2)) := by
  have hbase : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp : ContinuousAt (fun s : ℂ => (x:ℂ)^(s+1)/(s*(s+1))) 1 := by
    apply ContinuousAt.div _ (by fun_prop) (by norm_num)
    fun_prop (disch := exact hbase)
  have ht := zeta_logDeriv_residue_one.mul (hp.continuousWithinAt (s:={1}ᶜ)).tendsto
  convert ht using 1
  · ext s
    simp [zetaPerronIntegrand,div_eq_mul_inv,mul_assoc]
  · norm_num [show (1:ℂ)+1 = 2 by norm_num,Complex.cpow_ofNat]

/-- The residue at zero is the linear term in the integrated
Chebyshev explicit formula. -/
theorem zetaPerron_residue_zero (x : ℝ) (hx : 0 < x) :
    Tendsto (fun s : ℂ => s*zetaPerronIntegrand x s) (𝓝[≠] 0)
      (𝓝 (-(x:ℂ) * (Real.log (2*Real.pi):ℂ))) := by
  have hbase : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hζ := differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton 0
    (show (0:ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)
  have hld : ContinuousAt (logDeriv riemannZeta) 0 :=
    hζ.deriv.continuousAt.div hζ.continuousAt (by rw [riemannZeta_zero]; norm_num)
  have hpow : ContinuousAt (fun s : ℂ => (x:ℂ)^(s+1)) 0 := by fun_prop (disch := exact hbase)
  have hc : ContinuousAt (fun s : ℂ => -logDeriv riemannZeta s * (x:ℂ)^(s+1)/(s+1)) 0 :=
    (hld.neg.mul hpow).div (continuousAt_id.add continuousAt_const) (by norm_num)
  have hlog : Complex.log (2*(Real.pi:ℂ)) = (Real.log (2*Real.pi):ℂ) := by
    rw [Complex.ofReal_log (by positivity : 0 ≤ 2*Real.pi)]
    push_cast
    rfl
  have hs : -logDeriv riemannZeta 0 * (x:ℂ)^(0+1:ℂ)/(0+1) =
      -(x:ℂ) * (Real.log (2*Real.pi):ℂ) := by
    rw [logDeriv_apply,deriv_riemannZeta_zero,riemannZeta_zero,hlog]
    simp
    ring
  have ht : Tendsto (fun s : ℂ => -logDeriv riemannZeta s * (x:ℂ)^(s+1)/(s+1))
      (𝓝[≠] 0) (𝓝 (-(x:ℂ)*(Real.log (2*Real.pi):ℂ))) := by
    rw [← hs]
    exact hc.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℂ)) (a:=0)] with s hs
  change s ≠ 0 at hs
  unfold zetaPerronIntegrand
  rw [div_mul_eq_div_div]
  field_simp [hs]

/-- The k-th summand corresponds to the trivial zero -2(k+1). -/
def trivialZeroTerm (x : ℝ) (k : ℕ) : ℝ :=
  x^(1-2*((k:ℝ)+1) : ℝ) / ((2*((k:ℝ)+1))*(2*((k:ℝ)+1)-1))

theorem trivialZero_absolute_sum (x : ℝ) (hx : 1 < x) :
    Summable (fun k : ℕ => |trivialZeroTerm x k|) ∧
      (∑' k : ℕ, |trivialZeroTerm x k|) ≤ 1/(2*x*(1-x⁻¹^2)) := by
  have hx0 : 0 < x := by linarith
  have hr : x⁻¹^2 < 1 := by
    have := inv_lt_one_of_one_lt₀ hx
    nlinarith [inv_pos.mpr hx0]
  have hg := hasSum_geometric_of_lt_one (sq_nonneg x⁻¹) hr
  have hmajor := hg.summable.mul_left (1/(2*x))
  have hpoint (k : ℕ) : |trivialZeroTerm x k| ≤ (1/(2*x))*(x⁻¹^2)^k := by
    have hd : 2 ≤ (2*((k:ℝ)+1))*(2*((k:ℝ)+1)-1) := by
      nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    have he : x^(1-2*((k:ℝ)+1) : ℝ) = (x⁻¹^2)^k / x := by
      rw [show (1-2*((k:ℝ)+1)) = -(1+2*(k:ℝ)) by ring,Real.rpow_neg hx0.le,
        Real.rpow_add hx0,Real.rpow_one,Real.rpow_mul hx0.le,Real.rpow_natCast,
        show x^(2:ℝ) = x^2 by norm_num]
      simp [div_eq_mul_inv,mul_comm]
    unfold trivialZeroTerm
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hx0.le _) (by linarith)),he]
    calc
      _ ≤ ((x⁻¹^2)^k / x)/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
      _ = _ := by ring
  have hs : Summable (fun k : ℕ => |trivialZeroTerm x k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpoint hmajor
  refine ⟨hs,(hs.tsum_le_tsum hpoint hmajor).trans_eq ?_⟩
  rw [tsum_mul_left,hg.tsum_eq]
  simp only [one_div,mul_inv_rev]
  ring

end
end ChenSections.UpperSupportProof
