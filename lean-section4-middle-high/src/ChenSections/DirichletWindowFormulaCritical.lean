import ChenSections.DirichletWindowFormulaLaplace

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE DirichletLaplaceKernel
open scoped Topology ArithmeticFunction
noncomputable section

theorem logDeriv_continuousAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt (logDeriv χ.LFunction) s := by
  exact (DirichletCharacter.differentiable_LFunction hχ).deriv.continuous.continuousAt.div
    (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)

theorem critical_formula [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT (oneSided (1/2) x) (gammaOf ρ)) ∧
    positiveSum χ (1/2) x = spectralArch (parity χ) q (oneSided (1/2) x)
      - ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (oneSided (1/2) x) (gammaOf ρ)
      - ((x:ℂ)*(-logDeriv χ⁻¹.LFunction 1) - (-logDeriv χ⁻¹.LFunction 2)) := by
  have hmax (n : ℕ) : regularization n ≤ 3/2 := by
    unfold regularization
    have h : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  have hb' (n : ℕ) := uniform_transform (regularization_gt n).le (hmax n) hx
  obtain ⟨hs,hzero⟩ := zero_tendsto_of_bounds hq hprim (uniform_transform (le_refl _) (by norm_num) hx)
    hb' (transform_tendsto_half hx)
  have harch := (arch_tendsto_of_bounds (parity χ) q (parity_le_one' χ) hq.le
    (fun n => continuous_transform (leftWeight_integrable
      (lt_trans (by norm_num : (0:ℝ) < 1/2) (regularization_gt n)) (by linarith : 0 < x)))
    hb' (transform_tendsto_half hx)).const_mul (1/(2*Real.pi):ℂ)
  have h1 : Tendsto (fun n => ((regularization n+1/2 : ℝ):ℂ)) atTop (𝓝 1) := by
    convert Complex.continuous_ofReal.continuousAt.tendsto.comp (regularization_tendsto.add_const (1/2)) using 1 <;> norm_num [Function.comp_def]
  have h2 : Tendsto (fun n => ((regularization n+1/2+1 : ℝ):ℂ)) atTop (𝓝 2) := by
    convert h1.add_const (1:ℂ) using 1 <;> norm_num
  have h1' := (logDeriv_continuousAt χ⁻¹ (inv_ne_one hχ) 1 (by simp)).tendsto.comp h1
  have h2' := (logDeriv_continuousAt χ⁻¹ (inv_ne_one hχ) 2 (by norm_num)).tendsto.comp h2
  have hr := (harch.sub hzero).sub ((h1'.neg.const_mul (x:ℂ)).sub h2'.neg)
  refine ⟨hs,tendsto_nhds_unique ((positive_continuous χ x).continuousAt.tendsto.comp regularization_tendsto) ?_⟩
  apply hr.congr'
  exact Eventually.of_forall fun n => (regularized_formula χ hq hprim hχ (regularization_gt n) hx).symm

theorem kernel_at_zero [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x) (ρ : ℂ) (hρ : IsNontrivialZeroL χ ρ) :
    paperFT (oneSided (1/2) x) (gammaOf ρ) = (x:ℂ)^(ρ+1)/(ρ*(ρ+1)) := by
  rw [actual_gamma hprim hρ]
  change paperFT (leftWeight _ _) _ = _
  rw [leftWeight_transform (by norm_num) hx]
  have hcrit := GeneralizedRiemannHypothesis.primitive_zero_on_line q χ hprim ρ hρ.2.1 hρ.2.2 hρ.1
  have hs : ((1/2:ℝ):ℂ) + I*ρ.im = ρ := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hcrit]
  rw [hs]

theorem integrated_dirichlet [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 1 ≤ x) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * ((x:ℂ)^((ρ:ℂ)+1)/((ρ:ℂ)*(ρ+1)))) ∧
    (∑ n ∈ Finset.range ⌈x⌉₊, (χ n:ℂ)*(Λ n:ℂ)*(x-(n:ℝ))) =
      spectralArch (parity χ) q (oneSided (1/2) x) -
        ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * ((x:ℂ)^((ρ:ℂ)+1)/((ρ:ℂ)*(ρ+1))) -
        ((x:ℂ)*(-logDeriv χ⁻¹.LFunction 1) - (-logDeriv χ⁻¹.LFunction 2)) := by
  let Z := LZeros (LSeam_of hq hprim)
  have he (ρ : Z.carrier) := kernel_at_zero hprim (by linarith : 0 < x) ρ ρ.prop
  simpa only [positive_at_half,he] using critical_formula χ hq hprim (ne_one_of_primitive hq hprim) hx

theorem integrated_dirichlet_centered [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 1 ≤ x) :
    let Z := LZeros (LSeam_of hq hprim)
    (∑ n ∈ Finset.range ⌈x⌉₊, (χ n:ℂ)*(Λ n:ℂ)*(x-(n:ℝ))) =
      (spectralArch (parity χ) q (oneSided (1/2) x) - spectralArch (parity χ) q (oneSided (1/2) 1)) -
        ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * (((x:ℂ)^((ρ:ℂ)+1)-1)/((ρ:ℂ)*(ρ+1))) -
        ((x:ℂ)-1)*(-logDeriv χ⁻¹.LFunction 1) := by
  let Z := LZeros (LSeam_of hq hprim)
  obtain ⟨sx,h⟩ := integrated_dirichlet χ hq hprim hx
  obtain ⟨s1,h1⟩ := integrated_dirichlet χ hq hprim (le_refl (1:ℝ))
  have hz := sx.tsum_sub s1
  have he (ρ : Z.carrier) : (Z.mult ρ : ℂ) * (((x:ℂ)^((ρ:ℂ)+1)-1)/((ρ:ℂ)*(ρ+1))) =
      (Z.mult ρ : ℂ) * ((x:ℂ)^((ρ:ℂ)+1)/((ρ:ℂ)*(ρ+1))) -
      (Z.mult ρ : ℂ) * (((1:ℝ):ℂ)^((ρ:ℂ)+1)/((ρ:ℂ)*(ρ+1))) := by
    simp only [Complex.ofReal_one,Complex.one_cpow]
    ring
  dsimp only
  have hz' := (tsum_congr he).trans hz
  rw [hz']
  have hb : (∑ n ∈ Finset.range ⌈(1:ℝ)⌉₊, (χ n:ℂ)*(Λ n:ℂ)*(((1:ℝ):ℂ)-(n:ℝ))) = 0 := by norm_num
  rw [hb] at h1
  simp only [Complex.ofReal_one] at h1 ⊢
  linear_combination h - h1

end
end ChenSections.DirichletWindowFormula
