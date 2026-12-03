import ChenSections.DirichletPoissonZeroMass

namespace ChenSections.Section4Spectrum
open Complex Zeta23 Zeta23.ThmE DirichletWindowFormula DirichletGammaIntegral
open DirichletPoissonGamma
noncomputable section

/-- The signed constant returned by the verifier before forming a prime-column envelope. -/
def poissonOffset (σ D : ℝ) : ℝ := 2*D + 1/(3*σ^2) - Real.log 6.28

theorem signed_arch_bound {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 3) (κ : ℕ)
    (hκ : κ ≤ 1) (t f D : ℝ) (hf : 0 < f) :
    (Real.log (f/Real.pi) + (Complex.digamma (⟨(σ+κ)/2,t/2⟩ : ℂ)).re)/2 + D ≤
      (Real.log f + Real.log (4+|t|) + poissonOffset σ D)/2 := by
  have hd := GammaEstimate.height_digamma hσ hσ' κ hκ t
  dsimp only at hd
  have ht : 0 < |t|+4 := by positivity
  have hπ : Real.log 6.28 ≤ Real.log (2*Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d2])
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero] at hπ
  rw [Real.log_div ht.ne' (by norm_num : (2:ℝ)≠0),add_comm |t| 4] at hd
  rw [Real.log_div hf.ne' Real.pi_ne_zero]
  unfold poissonOffset
  linarith

theorem signed_poisson [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive)
    {a D : ℝ} (ha : 1/2 < a) (hupper : a+1/2 ≤ 3) (t : ℝ)
    (hshift : (((1/4+(parity χ:ℝ)/2+a/2:ℝ):ℂ) + I*(t/2:ℝ)) ∈ Complex.integerComplement)
    (he : (logDeriv χ.LFunction (((a+1/2:ℝ):ℂ)+I*t)).re ≤ D) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ:ℝ)*(a/(a^2+(ρ.val.im-t)^2))) ∧
      (∑' ρ : Z.carrier, (Z.mult ρ:ℝ)*(a/(a^2+(ρ.val.im-t)^2))) ≤
        (Real.log q+Real.log (4+|t|)+poissonOffset (a+1/2) D)/2 := by
  have hs := DirichletPoissonZeroMass.poisson_hasSum χ hq hprim ha t hshift
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hh := signed_arch_bound (σ:=a+1/2) (by linarith) hupper (parity χ)
    (parity_le_one' χ) t q D (by exact_mod_cast (Nat.zero_lt_of_lt hq))
  have hp : (((1/4+(parity χ:ℝ)/2+a/2:ℝ):ℂ)+I*(t/2:ℝ)) =
      (⟨((a+1/2)+(parity χ:ℝ))/2,t/2⟩:ℂ) := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im] <;> ring
  rw [verticalDigamma,hp]
  linarith

/-- The central or midpoint fixed-bin count, preserving the multiplicity of every zero. -/
theorem fixed_count {ι : Type*} (ord : ι → ℝ) (mult : ι → ℕ)
    {a r t C : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hs : Summable (fun ρ => (mult ρ:ℝ)*(a/(a^2+(ord ρ-t)^2))))
    (hb : (∑' ρ, (mult ρ:ℝ)*(a/(a^2+(ord ρ-t)^2))) ≤ C/2)
    (F : Finset ι) (hF : ∀ ρ ∈ F, |ord ρ-t| ≤ r) :
    (∑ ρ ∈ F, (mult ρ:ℝ)) ≤ (a^2+r^2)/(2*a)*C := by
  have den : 0 < a^2+r^2 := by positivity
  have point (ρ : ι) (hρ : ρ ∈ F) :
      (mult ρ:ℝ)*(a/(a^2+r^2)) ≤ (mult ρ:ℝ)*(a/(a^2+(ord ρ-t)^2)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha.le
      (by positivity) (add_le_add le_rfl ?_)) (Nat.cast_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF ρ hρ) 2
  have hz := (Finset.sum_le_sum point).trans ((hs.sum_le_tsum F
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg ha.le (by positivity)))).trans hb)
  rw [←Finset.sum_mul] at hz
  have hz' : (∑ ρ ∈ F, (mult ρ:ℝ))*a/(a^2+r^2) ≤ C/2 := by
    simpa only [mul_div_assoc] using hz
  calc
    _ ≤ (C/2)*(a^2+r^2)/a := (le_div_iff₀ ha).mpr ((div_le_iff₀ den).mp hz')
    _ = _ := by ring

end
end ChenSections.Section4Spectrum
