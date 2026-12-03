import ChenSections.DirichletWindowFormulaZeros
import ChenSections.DirichletWindowFormulaPrime

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology
noncomputable section

/-- The primitive Dirichlet explicit formula for a continuous compactly supported test
function whose transform has quadratic decay on the real axis. -/
theorem continuous_formula [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (k : ℝ → ℂ)
    (hk : Continuous k) (hkc : HasCompactSupport k)
    (hfourier : ∃ C : ℝ, ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) =
      literatureRHSchi (parity χ) q (coeff χ) k := by
  obtain ⟨C,hC⟩ := hfourier
  obtain ⟨hs,hleft⟩ := zero_tendsto hq hprim (hk.integrable_of_hasCompactSupport hkc) hC
  have hright := (prime_tendsto (coeff χ) hk hkc).neg.add
    ((arch_tendsto (parity χ) q (parity_le_one' χ) hq.le hk hkc hC).const_mul (1/(2*Real.pi):ℂ))
  refine ⟨hs,tendsto_nhds_unique hleft ?_⟩
  apply hright.congr'
  exact Eventually.of_forall fun n =>
    (EF_lit_chi_L hq hprim (smooth k n) (smooth_contDiff hk n) (smooth_compact hkc n)).2.symm

end
end ChenSections.DirichletWindowFormula
