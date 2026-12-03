import ChenSections.DirichletWindowFormulaArch
import Mathlib.Analysis.Normed.Group.Tannery
import ChenSections.GRHHypotheses

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology
noncomputable section

theorem actual_gamma [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) {ρ : ℂ} (hρ : IsNontrivialZeroL χ ρ) :
    gammaOf ρ = (ρ.im : ℂ) := by
  have h := GeneralizedRiemannHypothesis.primitive_zero_on_line q χ hprim ρ hρ.2.1 hρ.2.2 hρ.1
  unfold gammaOf
  apply (div_eq_iff Complex.I_ne_zero).2
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,h]

theorem zero_tendsto_of_bounds [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} {K : ℕ → ℝ → ℂ}
    {C : ℝ} (hC : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2))
    (hK : ∀ n (t : ℝ), ‖paperFT (K n) t‖ ≤ C/(1+t^2))
    (ht : ∀ t : ℝ, Tendsto (fun n => paperFT (K n) t) atTop (𝓝 (paperFT k t))) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    Tendsto (fun n => ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (K n) (gammaOf ρ))
      atTop (𝓝 (∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ))) := by
  let Z := LZeros (LSeam_of hq hprim)
  change Summable (fun ρ : Z.carrier => _) ∧ _
  obtain ⟨A,hA,hloc⟩ := localCountChi hq hprim
  have hsum := (WeilEF.zero_sum_inv_sq_gen Z hA
    (fun t => by change ((LZeros _).N _ _ : ℝ) ≤ _; rw [LZeros_N]; exact hloc t)).mul_left C
  have hg (ρ : Z.carrier) := actual_gamma hprim ρ.property
  have hb (f : ℝ → ℂ) (hf : ∀ t : ℝ, ‖paperFT f t‖ ≤ C/(1+t^2)) (ρ : Z.carrier) :
      ‖(Z.mult ρ:ℂ) * paperFT f (gammaOf ρ)‖ ≤ C*((Z.mult ρ:ℝ)/(1+Complex.normSq (gammaOf ρ))) := by
    rw [hg ρ,norm_mul,Complex.norm_natCast,Complex.normSq_ofReal]
    calc
      _ ≤ (Z.mult ρ : ℝ) * (C/(1+ρ.val.im^2)) := mul_le_mul_of_nonneg_left (hf _) (by positivity)
      _ = _ := by ring
  refine ⟨hsum.of_norm_bounded (hb k hC),tendsto_tsum_of_dominated_convergence hsum ?_ ?_⟩
  · intro ρ
    rw [hg ρ]
    exact tendsto_const_nhds.mul (ht _)
  · exact Eventually.of_forall fun n => hb _ (hK n)

theorem zero_tendsto [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} (hi : Integrable k)
    {C : ℝ} (hC : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    Tendsto (fun n => ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (smooth k n) (gammaOf ρ))
      atTop (𝓝 (∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ))) :=
  zero_tendsto_of_bounds hq hprim hC
    (fun n t => (smooth_transform_bound hi n t).trans (hC t)) (smooth_transform_tendsto hi)

end
end ChenSections.DirichletWindowFormula
