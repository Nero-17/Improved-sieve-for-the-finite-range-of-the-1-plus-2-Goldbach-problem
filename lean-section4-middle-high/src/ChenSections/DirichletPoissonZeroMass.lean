import ChenSections.GRHHypotheses
import ChenSections.DirichletPoissonGamma
import ChenSections.DirichletWindowFormulaPoissonMass
import ChenSections.LowerRowProofTrans
import ChenSections.LowerRowProofEulerLong

namespace ChenSections.DirichletPoissonZeroMass

open Complex Zeta23 Zeta23.ThmE DirichletWindowFormula DirichletLaplaceKernel
open DirichletGammaIntegral DirichletPoissonGamma

noncomputable section

private theorem integerComplement_of_gap {z : ℂ} (m : ℤ)
    (hlo : (m : ℝ) < z.re) (hhi : z.re < (m : ℝ) + 1) :
    z ∈ Complex.integerComplement := by
  rintro ⟨n, hn⟩
  have hre := congrArg Complex.re hn
  simp only [Complex.intCast_re] at hre
  have h₁ : m < n := by exact_mod_cast (hre.symm ▸ hlo)
  have h₂ : n < m + 1 := by
    exact_mod_cast (hre.symm ▸ hhi)
  omega

theorem poisson_hasSum [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) (τ : ℝ)
    (hshift : (((1/4 + (parity χ : ℝ)/2 + a/2 : ℝ) : ℂ) + I*(τ/2 : ℝ)) ∈
      Complex.integerComplement) :
    let Z := LZeros (LSeam_of hq hprim)
    HasSum (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * (a/(a^2+(ρ.val.im-τ)^2)))
      ((logDeriv χ.LFunction (((a+1/2:ℝ):ℂ)+I*τ)).re +
        (verticalDigamma (1/4 + (parity χ : ℝ)/2 + a/2) τ + Real.log (q/Real.pi))/2) := by
  let Z := LZeros (LSeam_of hq hprim)
  let weight := fun ρ : Z.carrier => (Z.mult ρ : ℝ) * (a/(a^2+(ρ.val.im-τ)^2))
  have hsum := (poisson_formula χ hq hprim ha τ).1.norm
  have hterm (ρ : Z.carrier) :
      ‖(Z.mult ρ : ℂ) * paperFT (modulate τ (poisson a)) (gammaOf ρ)‖ = 2 * weight ρ := by
    rw [actual_gamma hprim ρ.prop, transform_modulate]
    change ‖(Z.mult ρ : ℂ) * paperFT (evenWeight a) _‖ = _
    rw [evenWeight_transform_real (by linarith : 0 < a), norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold weight
    ring
  have hw : Summable weight := by
    apply (hsum.mul_left (1/2:ℝ)).congr
    intro ρ
    rw [hterm]
    ring
  have hm := poisson_mass χ hq hprim ha τ
  rw [poisson_arch ha.le (parity_le_one' χ) hq.le τ hshift, Complex.ofReal_re] at hm
  exact hm ▸ hw.hasSum

theorem quadratic_poisson [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) :
    let Z := LZeros (LSeam_of hq hprim)
    HasSum (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ((100/193 : ℝ) *
      ((((243/100:ℝ):ℂ)-ρ.val)⁻¹).re))
      ((Real.log q / 2 +
        ((Complex.digamma (((2.43 + (parity χ : ℝ))/2 : ℝ) : ℂ)).re - Real.log Real.pi)/2 +
        (logDeriv χ.LFunction (2.43 : ℂ)).re)/1.93) := by
  have hκ := parity_le_one' χ
  have hκ' : (parity χ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hshift : (((1/4 + (parity χ : ℝ)/2 + (1.93 : ℝ)/2 : ℝ) : ℂ) + I*((0:ℝ)/2:ℝ)) ∈
      Complex.integerComplement := by
    apply integerComplement_of_gap (m := 1) <;> norm_num <;>
      linarith [Nat.cast_nonneg (α := ℝ) (parity χ)]
  have hs := (poisson_hasSum χ hq hprim (show (1/2:ℝ) < 1.93 by norm_num) 0 hshift).mul_left (100/193:ℝ)
  let Z := LZeros (LSeam_of hq hprim)
  have hw (ρ : Z.carrier) : (((243/100:ℝ):ℂ)-ρ.val)⁻¹.re =
      (1.93 : ℝ)/(1.93^2+(ρ.val.im-0)^2) := by
    have hg := actual_gamma hprim ρ.prop
    have hre : ρ.val.re = 1/2 := by
      have hcritical := congrArg Complex.im hg
      simp [gammaOf] at hcritical
      linarith
    norm_num [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, pow_two]
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have hadd : (((1.93 + 1/2 : ℝ) : ℂ) + I*((0:ℝ):ℂ)) = (2.43 : ℂ) := by
    norm_num
  have hparam : (((1/4 + (parity χ : ℝ)/2 + (1.93:ℝ)/2 : ℝ) : ℂ) + I*((0:ℝ)/2:ℝ)) =
      (((2.43 + (parity χ : ℝ))/2 : ℝ) : ℂ) := by push_cast; ring
  convert hs using 1
  · ext ρ
    rw [hw]
    ring
  · rw [hadd, verticalDigamma, hparam, Real.log_div hq0.ne' Real.pi_ne_zero]
    ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem log_six_twenty_eight : (1.837:ℝ) ≤ Real.log 6.28 := by
  let b := LowerRowProof.Bound.logarithm (6.28 : ℚ)
  have hv : b.valid = true := by decide +kernel
  have hl : (1.837 : ℚ) ≤ b.lo := by decide +kernel
  exact_mod_cast (Rat.cast_le.mpr hl).trans ((b.sound hv).1)

theorem long_poisson_of_euler [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (τ : ℝ)
    (he : (logDeriv χ.LFunction (7/4 + I*τ)).re ≤ 0.964) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ((5/4:ℝ)/((5/4:ℝ)^2+(ρ.val.im-τ)^2))) ∧
    (∑' ρ : Z.carrier, (Z.mult ρ : ℝ) * ((5/4:ℝ)/((5/4:ℝ)^2+(ρ.val.im-τ)^2))) ≤
      (Real.log q + Real.log (4+|τ|) + 0.2)/2 := by
  have hκ := parity_le_one' χ
  have hshift : (((1/4 + (parity χ : ℝ)/2 + (5/4:ℝ)/2 : ℝ) : ℂ) + I*(τ/2:ℝ)) ∈
      Complex.integerComplement := by
    have hk : parity χ = 0 ∨ parity χ = 1 := by omega
    rcases hk with h | h
    · rw [h]
      exact integerComplement_of_gap 0 (by norm_num [Complex.add_re]) (by norm_num [Complex.add_re])
    · rw [h]
      exact integerComplement_of_gap 1 (by norm_num [Complex.add_re]) (by norm_num [Complex.add_re])
  have hs := poisson_hasSum χ hq hprim (show (1/2:ℝ) < 5/4 by norm_num) τ hshift
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have hb := GammaEstimate.poissonArchimedeanBound (σ:=7/4) (by norm_num) (by norm_num)
    (parity χ) hκ τ q 0.964 hq0
  dsimp only at hb
  rw [Real.log_mul hq0.ne' (by positivity : |τ|+4 ≠ 0), add_comm |τ| 4] at hb
  have hconstant : max (0:ℝ) (2*0.964 + 1/(3*(7/4:ℝ)^2)-Real.log 6.28) ≤ 0.2 := by
    apply max_le (by norm_num)
    linarith [log_six_twenty_eight]
  have hparam : (((1/4 + (parity χ : ℝ)/2 + (5/4:ℝ)/2 : ℝ) : ℂ) + I*(τ/2:ℝ)) =
      (⟨((7/4:ℝ)+(parity χ : ℝ))/2, τ/2⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im] <;> ring
  have hadd : (((5/4+1/2 : ℝ) : ℂ) + I*τ) = (7/4 : ℂ) + I*τ := by norm_num
  rw [hadd, verticalDigamma, hparam]
  linarith

theorem long_poisson [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (τ : ℝ) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℝ) * ((5/4:ℝ)/((5/4:ℝ)^2+(ρ.val.im-τ)^2))) ∧
    (∑' ρ : Z.carrier, (Z.mult ρ : ℝ) * ((5/4:ℝ)/((5/4:ℝ)^2+(ρ.val.im-τ)^2))) ≤
      (Real.log q + Real.log (4+|τ|) + 0.2)/2 :=
  long_poisson_of_euler χ hq hprim τ (LowerRowProof.individual_logDeriv_real_long χ τ)

end
end ChenSections.DirichletPoissonZeroMass
