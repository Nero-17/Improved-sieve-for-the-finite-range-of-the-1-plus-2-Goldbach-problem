import ChenSections.UpperErrorCharacterFormula
import ChenSections.UpperBranchEulerAtOne
import ChenSections.DirichletGammaIntegralSpectral

namespace ChenSections.UpperErrorCharacterRemainder

open Real UpperErrorCharacterDifference DirichletWindowFormula Zeta23.ThmE
noncomputable section

private theorem arch_euler_budget {q : ℕ} [NeZero q] {x : ℝ} (hx : 0<x)
    (hL : 200≤log x) (hq : log (q:ℝ)≤log x) :
    10*(1+log q+log (x+sqrt x))+100*(1+log q) ≤ 0.01*sqrt x*log x^2 := by
  have hp := sqrt_pos.mpr hx
  have h1 : 1≤x := by linarith [log_le_sub_one_of_pos hx]
  have hsq := sq_sqrt hx.le
  have hstep : sqrt x≤x := by nlinarith
  have hl := log_le_log (by positivity : 0<x+sqrt x) (show x+sqrt x≤2*x by linarith)
  rw [log_mul (by norm_num) hx.ne'] at hl
  have hs : 100 ≤ sqrt x := by
    have h := log_le_sub_one_of_pos hp
    rw [log_sqrt hx.le] at h
    linarith
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (log x))
  nlinarith only [hl,hq,log_two_lt_d9,hm,sq_nonneg (log x-200),hL]

theorem actual_first_difference [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hn : χ≠1) (hq : 3≤q) {x : ℝ} (hx : 0<x)
    (hL : 200≤log x) (hqL : log (q:ℝ)≤log x) :
    ExplicitFirstDifference χ x (sqrt x) := by
  have hs := sqrt_pos.mpr hx
  have he := UpperBranchEulerAtOne.norm_logDeriv_one (χ:=χ⁻¹) hq (isPrimitive_inv hprim)
    (inv_ne_one.mpr hn)
  have ha := DirichletGammaIntegral.spectralArch_difference_bound χ (by omega) hx hs
    (by linarith : 1≤log x)
  apply explicit_first_difference χ (by omega) hprim (by linarith [log_le_sub_one_of_pos hx]) hs
  exact ((norm_add_le _ _).trans (add_le_add ha he)).trans (arch_euler_budget hx hL hqL)

end
end ChenSections.UpperErrorCharacterRemainder
