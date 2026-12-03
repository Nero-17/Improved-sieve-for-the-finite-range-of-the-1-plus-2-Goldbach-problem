import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open MeasureTheory Real Set

theorem absolute_first_moment {m : ℝ} (hm : 0<m) :
    (∫ u : ℝ, |u| * Real.exp (-(2*m)*|u|)) = 1/(2*m^2) := by
  rw [integral_comp_abs (f:=fun u : ℝ => u*Real.exp (-(2*m)*u))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=2*m) (by norm_num) (by positivity)
  norm_num [Real.Gamma_add_one, neg_mul] at h
  simp_rw [neg_mul]
  rw [h]
  field_simp


theorem absolute_first_moment_integrable {m : ℝ} (hm : 0<m) :
    Integrable (fun u : ℝ => |u| * Real.exp (-(2*m)*|u|)) := by
  by_contra h
  have hz := integral_undef h
  rw [absolute_first_moment hm] at hz
  exact (ne_of_gt (show 0 < 1/(2*m^2) by positivity)) hz

theorem inverse_square_partial_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, 1/((j:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h : (1:ℝ)/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+2) := by
      field_simp
      nlinarith
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    linarith

end
end ChenSections.DirichletGammaIntegral
