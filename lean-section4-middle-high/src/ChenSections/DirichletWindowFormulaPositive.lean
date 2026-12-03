import ChenSections.DirichletWindowFormulaNegative
import ChenSections.DirichletWindowFormulaOneSided

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology ArithmeticFunction
noncomputable section

def positiveTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (a x : ℝ) (n : ℕ) : ℂ :=
  ((Λ n/Real.sqrt n : ℝ):ℂ) * ((χ n:ℂ) * oneSided a x (Real.log n))

def positiveSum {q : ℕ} (χ : DirichletCharacter ℂ q) (a x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, positiveTerm χ a x n

theorem positive_hasSum {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℝ) {x : ℝ}
    (hx : 1 ≤ x) : HasSum (positiveTerm χ a x) (positiveSum χ a x) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hnx : x ≤ (n:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_of_not_gt (Finset.mem_range.not.mp hn))
  rw [positiveTerm,oneSided_right a x _ (by linarith) (Real.log_le_log (by linarith) hnx)]
  simp

theorem positive_continuous {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    Continuous (fun a => positiveSum χ a x) := by
  unfold positiveSum positiveTerm oneSided
  fun_prop

theorem positive_at_half {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} :
    positiveSum χ (1/2) x = ∑ n ∈ Finset.range ⌈x⌉₊, (χ n:ℂ)*(Λ n:ℂ)*(x-(n:ℝ)) := by
  apply Finset.sum_congr rfl
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [positiveTerm]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnx : (n:ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  have he : Real.exp ((1/2)*Real.log n) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,mul_comm]
  rw [positiveTerm,oneSided,Real.exp_log hp,max_eq_left (sub_nonneg.mpr hnx.le),he]
  push_cast
  field_simp [show (Real.sqrt n : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hp).ne']

theorem prime_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {a x : ℝ} (ha : 1/2 < a) (hx : 1 ≤ x) :
    ∑' n : ℕ, primeTerm (coeff χ) (oneSided a x) n = positiveSum χ a x +
      ((x:ℂ)*(-logDeriv χ⁻¹.LFunction ((a+1/2:ℝ):ℂ)) -
        (-logDeriv χ⁻¹.LFunction ((a+1/2+1:ℝ):ℂ))) := by
  have h := (positive_hasSum χ a hx).add (negative_sum χ⁻¹ (inv_ne_one hχ) ha hx)
  apply HasSum.tsum_eq (h.congr_fun ?_)
  intro n
  simp only [positiveTerm,negativeTerm,primeTerm,coeff,inv_coeff_eq_conj]
  ring

end
end ChenSections.DirichletWindowFormula
