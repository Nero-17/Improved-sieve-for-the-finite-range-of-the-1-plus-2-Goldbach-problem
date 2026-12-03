import ChenSections.DirichletWindowFormulaEuler
import ChenSections.DirichletWindowFormulaLimit

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology
noncomputable section

theorem oneSided_formula_of_decay [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {a x : ℝ} (ha : 1/2 < a) (hx : 0 < x)
    (hi : Integrable (oneSided a x))
    {C : ℝ} (hFT : ∀ t : ℝ, ‖paperFT (oneSided a x) t‖ ≤ C/(1+t^2)) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT (oneSided a x) (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (oneSided a x) (gammaOf ρ) =
      literatureRHSchi (parity χ) q (coeff χ) (oneSided a x) := by
  have ha0 : 0 < a := by linarith
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hFT 0)
  refine formula_of_limit χ hq hprim (K:=fun n : ℕ => cutoff a x n)
    (fun n => cutoff_continuous _ _ _) (fun n => cutoff_compact _ _ _ hx (by positivity)) (C:=4*C)
    (fun t => (hFT t).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))) ?_ ?_
    (cutoff_prime_tendsto (coeff χ) (fun n => DirichletCharacter.norm_le_one χ _) ha hx)
  · intro n t
    rw [cutoff_transform hi,norm_mul,norm_mul]
    calc
      _ ≤ (2*2)*(C/(1+t^2)) := mul_le_mul
        (mul_le_mul (shiftFactor_le ha0.le (by positivity) t)
          (shiftFactor_le (show 0 ≤ a+1 by linarith) (by positivity) t) (norm_nonneg _) (by norm_num))
        (hFT t) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · intro t
    simp_rw [cutoff_transform hi]
    simpa only [one_mul] using ((shiftFactor_tendsto ha0 t).mul
      (shiftFactor_tendsto (by linarith : 0 < a+1) t)).mul_const (paperFT (oneSided a x) t)

end
end ChenSections.DirichletWindowFormula
