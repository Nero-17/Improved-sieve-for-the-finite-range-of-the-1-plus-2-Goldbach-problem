import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two elementary Fourier bounds for a derivative proportional to
u⁻² on one of the three smooth pieces of the long-prime window. -/

namespace ChenSections.LowerSwitchedProofFourier
open MeasureTheory Set Complex
open scoped Interval
noncomputable section

def phase (w t : ℝ) : ℂ := exp (I*(w:ℂ)*(t:ℂ))

theorem phase_norm (w t : ℝ) : ‖phase w t‖ = 1 := by
  simp [phase,norm_exp,mul_re,mul_im]

private theorem phase_deriv (w t : ℝ) :
    HasDerivAt (phase w) (I*(w:ℂ)*phase w t) t := by
  have hx := ((hasDerivAt_id t).ofReal_comp.const_mul (I*(w:ℂ))).cexp
  convert hx using 1 <;> first | rfl | simp [phase,mul_comm]

theorem rate_integral {a b : ℝ} (w : ℝ) (g dg : ℝ → ℂ)
    (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (dg t) t)
    (hdg : IntervalIntegrable dg volume a b) :
    (I*(w:ℂ))*(∫ t in a..b, g t*phase w t) =
      g b*phase w b-g a*phase w a-(∫ t in a..b, dg t*phase w t) := by
  have he : Continuous (phase w) := by unfold phase; fun_prop
  have hde : Continuous (fun t : ℝ => (I*(w:ℂ))*phase w t) := continuous_const.mul he
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun t ht => (hg t ht).hasDerivWithinAt) (fun t _ => (phase_deriv w t).hasDerivWithinAt)
    hdg (hde.intervalIntegrable a b)
  rw [←intervalIntegral.integral_const_mul]
  convert h using 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem recip_deriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹) (-1/t^2) t := by
  convert (hasDerivAt_id t).inv ht using 1 <;> first | rfl | ring

private theorem recip_sq_deriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => 1/x^2) (-(2/t^3)) t := by
  convert (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht) using 1
  field_simp [ht] <;> ring

theorem inverse_square_piece {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℝ) :
    let F := ∫ t in a..b, ((1/t^2:ℝ):ℂ)*phase w t
    ‖F‖ ≤ 1/a-1/b ∧ |w| * ‖F‖ ≤ 2/a^2 := by
  dsimp only
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have hc₂ : ContinuousOn (fun t : ℝ => 1/t^2) (Set.uIcc a b) :=
    by
    have denominator : ContinuousOn (fun t : ℝ => t ^ 2) (Set.uIcc a b) := continuousOn_id.pow 2
    exact continuousOn_const.div denominator (fun t ht => pow_ne_zero 2 (hpos t ht).ne')
  have hc₃ : ContinuousOn (fun t : ℝ => 2/t^3) (Set.uIcc a b) :=
    by
    have denominator : ContinuousOn (fun t : ℝ => t ^ 3) (Set.uIcc a b) := continuousOn_id.pow 3
    exact continuousOn_const.div denominator (fun t ht => pow_ne_zero 3 (hpos t ht).ne')
  have hf₂ : (∫ t in a..b, 1/t^2) = 1/a-1/b := by
    have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt (fun x : ℝ => -x⁻¹) (1/t^2) t := by
      convert (recip_deriv (hpos t ht).ne').neg using 1 <;> first | rfl | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc₂.intervalIntegrable]
    ring
  have hf₃ : (∫ t in a..b, 2/t^3) = 1/a^2-1/b^2 := by
    have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt (fun x : ℝ => -(1/x^2)) (2/t^3) t := by
      convert (recip_sq_deriv (hpos t ht).ne').neg using 1 <;> first | rfl | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc₃.intervalIntegrable]
    ring
  have hmag := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (g:=fun t : ℝ => 1/t^2)
    (f:=fun t : ℝ => ((1/t^2:ℝ):ℂ)*phase w t)
    hab (Filter.Eventually.of_forall fun t _ => by
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)])
    hc₂.intervalIntegrable
  refine ⟨hmag.trans_eq hf₂,?_⟩
  have hmag' := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (g:=fun t : ℝ => 2/t^3)
    (f:=fun t : ℝ => ((-(2/t^3):ℝ):ℂ)*phase w t)
    hab (Filter.Eventually.of_forall fun t ht => by
      rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg,
        abs_of_nonneg (div_nonneg (by norm_num) (pow_nonneg (ha.trans ht.1).le 3))])
    hc₃.intervalIntegrable
  rw [hf₃] at hmag'
  have hD (t : ℝ) (ht : t ∈ Set.uIcc a b) := (recip_sq_deriv (hpos t ht).ne').ofReal_comp
  have hi := rate_integral w (fun t : ℝ => ((1/t^2:ℝ):ℂ)) (fun t : ℝ => ((-(2/t^3):ℝ):ℂ)) hD
    ((Complex.continuous_ofReal.comp_continuousOn hc₃.neg).intervalIntegrable)
  have hN := congrArg norm hi
  simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hN
  rw [hN]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hmag').trans ?_)
  simp only [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/b^2),
    abs_of_nonneg (by positivity : 0 ≤ 1/a^2)]
  exact le_of_eq (by ring)

end
end ChenSections.LowerSwitchedProofFourier
