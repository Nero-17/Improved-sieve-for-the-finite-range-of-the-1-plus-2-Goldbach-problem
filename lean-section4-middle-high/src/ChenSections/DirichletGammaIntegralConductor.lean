import ChenSections.DirichletGammaIntegralDifferenceBound
import ChenSections.DirichletGammaIntegralConductorBase

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23

theorem gamma_conductor_difference_integral_bound {x h b q : ℝ} (hx : 0<x) (hh : 0<h)
    (hlog : 1≤Real.log x) (hq : 1≤q) (hb : 1/4≤b) (hb' : b<1) :
    ‖(1/(2*Real.pi):ℂ)*(∫ t : ℝ, paperFT (difference x h) t*
      ((verticalDigamma b t+Real.log (q/Real.pi):ℝ):ℂ))‖ ≤ 10*(1+Real.log q+Real.log (x+h)) := by
  have hx1 : 1≤x := by
    rw [← Real.exp_log hx]
    exact Real.one_le_exp (by linarith)
  obtain ⟨C,hC⟩ := difference_decay hx hh
  rw [gamma_conductor_integral_eq (difference_continuous x h) (difference_integrable hx hh)
    hC (show 0 < b by linarith) hb',difference_zero hx1 hh,one_mul]
  exact gamma_conductor_difference_bound hx hh hlog hq hb hb'

end
end ChenSections.DirichletGammaIntegral
