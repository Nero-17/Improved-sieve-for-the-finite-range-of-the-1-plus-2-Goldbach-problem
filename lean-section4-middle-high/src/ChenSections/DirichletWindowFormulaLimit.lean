import ChenSections.DirichletWindowFormula

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology
noncomputable section

theorem formula_of_limit [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} {K : ℕ → ℝ → ℂ}
    (hc : ∀ n, Continuous (K n)) (hcs : ∀ n, HasCompactSupport (K n))
    {C : ℝ} (hb : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2))
    (hb' : ∀ n (t : ℝ), ‖paperFT (K n) t‖ ≤ C/(1+t^2))
    (ht : ∀ t : ℝ, Tendsto (fun n => paperFT (K n) t) atTop (𝓝 (paperFT k t)))
    (hp : Tendsto (fun j => ∑' n : ℕ, primeTerm (coeff χ) (K j) n) atTop
      (𝓝 (∑' n : ℕ, primeTerm (coeff χ) k n))) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) =
      literatureRHSchi (parity χ) q (coeff χ) k := by
  obtain ⟨hs,hleft⟩ := zero_tendsto_of_bounds hq hprim hb hb' ht
  have harch := arch_tendsto_of_bounds (parity χ) q (parity_le_one' χ) hq.le
    (fun n => continuous_transform ((hc n).integrable_of_hasCompactSupport (hcs n))) hb' ht
  refine ⟨hs,tendsto_nhds_unique hleft ?_⟩
  apply (hp.neg.add (harch.const_mul (1/(2*Real.pi):ℂ))).congr'
  exact Eventually.of_forall fun n =>
    (continuous_formula χ hq hprim (K n) (hc n) (hcs n) ⟨C,hb' n⟩).2.symm

end
end ChenSections.DirichletWindowFormula
