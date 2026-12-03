import ChenSections.DirichletWindowFormulaJensenBounds
import ChenSections.UpperErrorCharacterRemainder

namespace ChenSections.DirichletWindowFormula
open UpperErrorCharacterAbel UpperErrorCharacterRemainder Zeta23.ThmE
noncomputable section

private theorem primitive_modulus_ge_three {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hprim : χ.IsPrimitive) : 3 ≤ q := by
  by_contra h
  have h2 : q = 2 := by omega
  subst q
  apply ne_one_of_primitive hq hprim
  apply MulChar.ext
  intro u
  rw [Subsingleton.elim u 1]
  simp

theorem mangoldt_low_conductor_actual [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (hL : 400 ≤ Real.log x) (hqL : Real.log (q:ℝ) ≤ Real.log x / 2) :
    ‖mangoldtCharacter χ x‖ ≤ 4.05*Real.sqrt x*(Real.log x)^2 :=
  mangoldt_low_conductor_bound χ hq hprim hx hL hqL
    (actual_first_difference χ hprim (ne_one_of_primitive hq hprim) (primitive_modulus_ge_three hq hprim)
      hx (by linarith) (by linarith))

theorem mangoldt_general_actual [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (hL : 200 ≤ Real.log x) (hqL : Real.log (q:ℝ) ≤ Real.log x) :
    ‖mangoldtCharacter χ x‖ ≤ 7*Real.sqrt x*(Real.log x)^2 :=
  mangoldt_general_bound χ hq hprim hx hL hqL
    (actual_first_difference χ hprim (ne_one_of_primitive hq hprim) (primitive_modulus_ge_three hq hprim) hx hL hqL)

end
end ChenSections.DirichletWindowFormula
