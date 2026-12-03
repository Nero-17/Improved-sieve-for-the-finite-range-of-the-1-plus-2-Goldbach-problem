import ChenSections.UpperErrorCharacterDifference
import ChenSections.DirichletWindowFormulaCritical

namespace ChenSections.UpperErrorCharacterDifference

open Finset Real DirichletWindowFormula Zeta23.ThmE
noncomputable section

theorem integrated_eq_strict {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0≤x) :
    integratedCharacter χ x =
      ∑ n ∈ range ⌈x⌉₊, (χ n:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ)*(x-(n:ℝ)) := by
  unfold integratedCharacter
  have hsub : range ⌈x⌉₊ ⊆ Icc 0 ⌊x⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ ((mem_range.mp hn).trans_le
      (Nat.ceil_le_floor_add_one x))⟩
  rw [←sum_subset hsub (fun n hn hn' => ?_)]
  · apply sum_congr rfl
    intro n _
    push_cast
    ring
  · have hnx : (n:ℝ)≤x := (Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2
    have hx' : x≤(n:ℝ) := (Nat.ceil_le).mp (Nat.le_of_not_gt (fun h => hn' (mem_range.mpr h)))
    rw [show x-(n:ℝ)=0 by linarith]
    simp

/-- Actual first-difference identity from the continuous Weil formula, with the
archimedean difference and logarithmic derivative gathered in the remainder. -/
theorem explicit_first_difference [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hprim : χ.IsPrimitive) {x h : ℝ} (hx : 1≤x) (hh : 0<h)
    (hrem : ‖(spectralArch (parity χ) q (oneSided (1/2) (x+h))-
        spectralArch (parity χ) q (oneSided (1/2) x))/(h:ℂ)+logDeriv χ⁻¹.LFunction 1‖ ≤
      0.01*sqrt x*log x^2) : ExplicitFirstDifference χ x h := by
  let Z := LZeros (LSeam_of hq hprim)
  let f (t : ℝ) (ρ : Z.carrier) : ℂ := (Z.mult ρ:ℂ)*((t:ℂ)^((ρ:ℂ)+1)/((ρ:ℂ)*(ρ+1)))
  obtain ⟨sx,ex⟩ := integrated_dirichlet χ hq hprim hx
  obtain ⟨sy,ey⟩ := integrated_dirichlet χ hq hprim (x:=x+h) (by linarith)
  change Summable (f x) at sx
  change Summable (f (x+h)) at sy
  have ht (ρ : Z.carrier) : (Z.mult ρ:ℂ)*zeroDifference ρ x h =
      (f (x+h) ρ-f x ρ)/(h:ℂ) := by
    dsimp [f,zeroDifference]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hs := (sy.sub sx).div_const (h:ℂ)
  have hsum : Summable (fun ρ : Z.carrier => (Z.mult ρ:ℂ)*zeroDifference ρ x h) := by
    simpa only [ht,Pi.sub_apply] using hs
  have he : ∑' ρ : Z.carrier, (Z.mult ρ:ℂ)*zeroDifference ρ x h =
      ((∑' ρ, f (x+h) ρ)-(∑' ρ, f x ρ))/(h:ℂ) := by
    simp only [ht,tsum_div_const,sy.tsum_sub sx]
  refine ⟨hsum.norm,_,?_,hrem⟩
  rw [integrated_eq_strict χ (by linarith : 0≤x+h),integrated_eq_strict χ (by linarith : 0≤x),
    ex,ey]
  change _ = -(∑' ρ : Z.carrier, (Z.mult ρ:ℂ)*zeroDifference ρ x h)+_
  rw [he]
  dsimp [f,Z]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  ring

end
end ChenSections.UpperErrorCharacterDifference
