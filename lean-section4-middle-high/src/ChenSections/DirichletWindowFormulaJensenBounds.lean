import ChenSections.DirichletWindowFormulaJensenBridge
import ChenSections.UpperErrorCharacterNumeric

namespace ChenSections.DirichletWindowFormula
open UpperErrorCharacterDifference UpperErrorCharacterAbel UpperErrorCharacterZeros
open Zeta23.ThmE
noncomputable section

theorem mangoldt_low_conductor_bound [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (hL : 400 ≤ Real.log x) (hqL : Real.log (q:ℝ) ≤ Real.log x/2)
    (hD : ExplicitFirstDifference χ x (Real.sqrt x)) :
    ‖mangoldtCharacter χ x‖ ≤ 4.05*Real.sqrt x*(Real.log x)^2 := by
  have h := mangoldt_bound_of_finite χ hq hprim hx (by linarith) hD (C:=4.02)
    (fun F hf => finite_low_conductor_sum χ (ne_one_of_primitive hq hprim) F hf hx hL hqL)
  norm_num at h ⊢
  exact h

theorem mangoldt_general_bound [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (hL : 200 ≤ Real.log x) (hqL : Real.log (q:ℝ) ≤ Real.log x)
    (hD : ExplicitFirstDifference χ x (Real.sqrt x)) :
    ‖mangoldtCharacter χ x‖ ≤ 7*Real.sqrt x*(Real.log x)^2 := by
  have h := mangoldt_bound_of_finite χ hq hprim hx hL hD (C:=6.97)
    (fun F hf => finite_general_sum χ (ne_one_of_primitive hq hprim) F hf hx hL hqL)
  norm_num at h ⊢
  exact h

end
end ChenSections.DirichletWindowFormula
