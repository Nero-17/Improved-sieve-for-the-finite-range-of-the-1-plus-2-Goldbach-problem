import ChenSections.GRHHypotheses
import ChenSections.DirichletWindowFormulaLaplace
import ChenSections.LowerOrdinaryProofExplicit

namespace ChenSections.LowerOrdinaryProof
open DirichletWindowFormula DirichletLaplaceKernel Complex Zeta23 Zeta23.ThmE
open scoped ArithmeticFunction.vonMangoldt Classical
noncomputable section

theorem positive_quadratic {f N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ f) :
    positiveSum χ (3/2) N = (N : ℂ)^2 * fullColumn N f χ := by
  unfold positiveSum fullColumn
  rw [Nat.ceil_natCast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [positiveTerm,mangoldtWeight]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnx : (n:ℝ) < N := by exact_mod_cast Finset.mem_range.mp hn
  have he : Real.exp ((3/2)*Real.log n) = (n:ℝ)*Real.sqrt n := by
    rw [show (3/2:ℝ)*Real.log n = Real.log n + Real.log n*(1/2) by ring,
      Real.exp_add,Real.exp_log hp,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp]
  rw [positiveTerm,oneSided,Real.exp_log hp,max_eq_left (sub_nonneg.mpr hnx.le),he,mangoldtWeight]
  push_cast
  field_simp [show (Real.sqrt n : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hp).ne',
    show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne']

theorem quadratic_transform [GeneralizedRiemannHypothesis] {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}
    (hp : χ.IsPrimitive) {x : ℝ} (hx : 0 < x) (ρ : ℂ) (hρ : IsNontrivialZeroL χ ρ) :
    paperFT (oneSided (3/2) x) (gammaOf ρ) = (x:ℂ)^(ρ+2)/((ρ+1)*(ρ+2)) := by
  rw [actual_gamma hp hρ]
  change paperFT (leftWeight _ _) _ = _
  rw [leftWeight_transform (by norm_num) hx]
  have hc := GeneralizedRiemannHypothesis.primitive_zero_on_line f χ hp ρ hρ.2.1 hρ.2.2 hρ.1
  have he : ((3/2:ℝ):ℂ) + I*ρ.im = ρ+1 := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hc] <;> norm_num
  rw [he,show ρ+1+1=ρ+2 by ring]

/-- Exact quadratic formula before bounding the gamma and Euler terms.
The zero sum uses the actual primitive Dirichlet multiset. -/
theorem quadratic_dirichlet_formula [GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hf : 1 < f) (hp : χ.IsPrimitive) (hnon : χ ≠ 1) (hN : 0<N) :
    let Z := LZeros (LSeam_of hf hp)
    (N : ℂ)^2 * fullColumn N f χ =
      spectralArch (parity χ) f (oneSided (3/2) N) -
      ∑' ρ : Z.carrier, (Z.mult ρ:ℂ) * ((N:ℂ)^((ρ:ℂ)+2)/(((ρ:ℂ)+1)*(ρ+2))) -
      ((N:ℂ)*(-logDeriv χ⁻¹.LFunction 2) - (-logDeriv χ⁻¹.LFunction 3)) := by
  let Z := LZeros (LSeam_of hf hp)
  have he (ρ : Z.carrier) := quadratic_transform hp (by exact_mod_cast hN : 0 < (N:ℝ)) ρ ρ.prop
  have h := regularized_formula χ hf hp hnon (by norm_num : (1/2:ℝ)<3/2)
    (by exact_mod_cast hN : (1:ℝ) ≤ N)
  simpa only [positive_quadratic hN,he,show (3/2:ℝ)+1/2=2 by norm_num,
    show (2:ℝ)+1=3 by norm_num,Complex.ofReal_ofNat,Complex.ofReal_natCast] using h

end
end ChenSections.LowerOrdinaryProof
