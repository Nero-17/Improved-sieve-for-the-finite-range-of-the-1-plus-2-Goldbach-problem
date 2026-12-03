import ChenSections.Section4SpectralFormula
import ChenSections.Section4SpectralArea
import ChenSections.DirichletGammaIntegralSupported
import ChenSections.DirichletGammaIntegralSpectral
import ChenSections.SharedWindowsPowerWeil

namespace ChenSections.Section4Spectrum.Window
open Complex MeasureTheory Set Finset Zeta23 Zeta23.ThmE
open DirichletWindowFormula DirichletGammaIntegral LowerSwitchedProofFourier
open LowerSwitchedProofMellin
noncomputable section

theorem arch_bound (W : Window) (τ : ℝ) {κ : ℕ} (hκ : κ≤1) (q : ℕ) :
    ‖spectralArch κ q (W.test τ)‖ ≤
      W.area*Real.exp (-W.left/2)/(1-Real.exp (-2*W.left)) := by
  obtain ⟨C,hC⟩ := W.modulated_decay τ
  have hc := W.continuous_test τ
  have hi : Integrable (W.test τ) := hc.integrable_of_hasCompactSupport (W.compact_test τ)
  have hs : Function.support (W.test τ) ⊆ Ici W.left := by
    intro u hu
    by_contra h
    exact hu (by simp [test,weight,W.left_zero (le_of_not_ge h)])
  have hzero : W.test τ 0 = 0 := by simp [test,weight,W.left_zero W.positive.le]
  rw [spectralArch_eq hc hi hC hκ,hzero,zero_mul,add_zero]
  have hκ' : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  apply supported_gamma_bound hc hi hC (by linarith [Nat.cast_nonneg (α:=ℝ) κ])
    (by linarith) W.positive hs
  simp_rw [W.test_norm]
  exact W.integral_weight.le

def mangoldtColumn (W : Window) {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (τ : ℝ) : ℂ :=
  ∑ n ∈ range N, ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ):ℂ) *
    ((W.ramp (Real.log n):ℂ)*χ (n:ZMod q))*(n:ℂ)^(-critical τ)

private theorem critical_phase {n : ℕ} (hn : n ≠ 0) (τ : ℝ) :
    (n:ℂ)^(-critical τ) = (Real.sqrt n:ℂ)⁻¹ * phase (-τ) (Real.log n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_log hp.le]
  have hh : (Real.sqrt n:ℂ)⁻¹ = Complex.exp (-(1/2:ℂ)*(Real.log n:ℂ)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,Complex.ofReal_exp,←Complex.exp_neg]
    push_cast
    ring_nf
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),hl,hh,phase,←Complex.exp_add,critical]
  congr 1
  push_cast
  ring

theorem mangoldt_eq (W : Window) {q N : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (hN : 0<N) (hcut : W.right ≤ Real.log N) :
    ∑' n : ℕ, primeTerm (coeff χ) (W.test τ) n = W.mangoldtColumn χ N τ := by
  have term (n : ℕ) : primeTerm (coeff χ) (W.test τ) n =
      ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ):ℂ) *
        ((W.ramp (Real.log n):ℂ)*χ (n:ZMod q))*(n:ℂ)^(-critical τ) := by
    have hz : W.test τ (-Real.log n) = 0 := by
      have hn : -(Real.log n) ≤ W.left := by
        linarith [LongWindowsPower.log_nat_nonneg n,W.positive]
      simp [test,weight,W.left_zero hn]
    rw [primeTerm,hz]
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    rw [critical_phase hn,test,weight]
    change _ * (χ _ * _ + _ * 0) = _
    push_cast
    ring
  calc
    _ = ∑ n ∈ range N, primeTerm (coeff χ) (W.test τ) n := by
      apply tsum_eq_sum
      intro n hn
      have h : N ≤ n := Nat.le_of_not_gt (mem_range.not.mp hn)
      have hl := hcut.trans (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast h : (N:ℝ)≤n))
      rw [term,W.right_zero hl]
      simp
    _ = _ := sum_congr rfl (fun n _ => term n)

/-- The finite physical column meets the actual critical ordinates and the geometric gamma fee. -/
theorem mangoldt_bound (W : Window) [GeneralizedRiemannHypothesis] {q N : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hprim : χ.IsPrimitive) (τ : ℝ)
    (hN : 0<N) (hcut : W.right ≤ Real.log N) :
    let Z := LZeros (LSeam_of hq hprim)
    ‖W.mangoldtColumn χ N τ‖ ≤
      (∑' ρ : Z.carrier, (Z.mult ρ:ℝ)*‖W.transform (ρ.val.im-τ)‖) +
        W.area*Real.exp (-W.left/2)/(1-Real.exp (-2*W.left)) := by
  let Z := LZeros (LSeam_of hq hprim)
  obtain ⟨hs,hz⟩ := W.explicit_formula χ hq hprim τ
  change _ = -(∑' n : ℕ, primeTerm (coeff χ) (W.test τ) n) +
    spectralArch (parity χ) q (W.test τ) at hz
  rw [W.mangoldt_eq χ τ hN hcut] at hz
  have he : W.mangoldtColumn χ N τ = spectralArch (parity χ) q (W.test τ) -
      ∑' ρ : Z.carrier, (Z.mult ρ:ℂ)*paperFT (W.test τ) (gammaOf ρ) := by
    rw [hz]; ring
  rw [he]
  have hnorm := norm_tsum_le_tsum_norm hs.norm
  have ht (ρ : Z.carrier) : ‖(Z.mult ρ:ℂ)*paperFT (W.test τ) (gammaOf ρ)‖ =
      (Z.mult ρ:ℝ)*‖W.transform (ρ.val.im-τ)‖ := by
    rw [actual_gamma hprim ρ.prop,W.transform_shift,norm_mul,Complex.norm_natCast]
  have hsum : ‖∑' ρ : Z.carrier, (Z.mult ρ:ℂ)*paperFT (W.test τ) (gammaOf ρ)‖ ≤
      ∑' ρ : Z.carrier, (Z.mult ρ:ℝ)*‖W.transform (ρ.val.im-τ)‖ :=
    hnorm.trans_eq (tsum_congr ht)
  exact (norm_sub_le _ _).trans ((add_le_add (W.arch_bound τ (parity_le_one' χ) q)
    hsum).trans_eq (add_comm _ _))

end
end ChenSections.Section4Spectrum.Window
