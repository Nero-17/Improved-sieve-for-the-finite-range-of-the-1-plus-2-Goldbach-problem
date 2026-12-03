import ChenSections.UpperSupportProofZeroInverse
import ChenSections.UpperSupportProofZetaResidues
import Mathlib.Analysis.PSeries

namespace ChenSections.UpperSupportProof

open Complex MeasureTheory IntegratedZetaPerron
noncomputable section

/-- The constant term in the logarithmic derivative has integrated
Perron inverse x-1 on x>1. -/
theorem pure_perron_inverse (x : ℝ) (hx : 1<x) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (x:ℂ)^(perronLine t+1)/(perronLine t*(perronLine t+1))) =
      ((x-1:ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hb : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hi := invert_triangle (inv_pos.mpr hx0)
  rw [max_eq_left (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hx).le)] at hi
  have hrew (t : ℝ) :
      (x:ℂ)^(perronLine t+1)/(perronLine t*(perronLine t+1)) =
      (x:ℂ)*(((x⁻¹:ℝ):ℂ)^(-perronLine t) * (1/(perronLine t*(perronLine t+1)))) := by
    rw [reciprocal_cpow x hx0,Complex.cpow_def_of_ne_zero hb,Complex.cpow_def_of_ne_zero hb,
      mul_add,Complex.exp_add,mul_one,Complex.exp_log hb]
    ring
  simp_rw [hrew]
  rw [integral_const_mul,←mul_smul_comm,hi]
  push_cast
  field_simp

def trivialZero (k : ℕ) : ℂ := -2*((k:ℂ)+1)

theorem trivialZero_inv_norm (k : ℕ) : ‖(trivialZero k)⁻¹‖ = (2*((k:ℝ)+1))⁻¹ := by
  have he : trivialZero k = ((-2*((k:ℝ)+1):ℝ):ℂ) := by push_cast; rfl
  rw [he,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (show -2*((k:ℝ)+1) ≤ 0 by
    linarith [Nat.cast_nonneg (α:=ℝ) k])]
  ring_nf

theorem trivialZero_norm_summable :
    Summable (fun k : ℕ => ‖(trivialZero k)⁻¹‖^(3/2:ℝ)) := by
  have hg := Real.summable_nat_rpow.mpr (show (-3/2:ℝ) < -1 by norm_num)
  have hs : Summable (fun k : ℕ => ((k:ℝ)+1)^(-3/2:ℝ)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 hg
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) _) _ hs
  intro k
  rw [trivialZero_inv_norm,Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity)]
  convert Real.rpow_le_rpow_of_nonpos (show 0 < (k:ℝ)+1 by positivity)
    (show (k:ℝ)+1 ≤ 2*((k:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) k])
    (show (-3/2:ℝ) ≤ 0 by norm_num) using 1
  norm_num

theorem trivialZero_complex_term (x : ℝ) (hx : 1<x) (k : ℕ) :
    (x:ℂ)^(trivialZero k+1)/(trivialZero k*(trivialZero k+1)) = (trivialZeroTerm x k:ℂ) := by
  unfold trivialZero trivialZeroTerm
  rw [Complex.ofReal_div,Complex.ofReal_cpow (by linarith : 0 ≤ x)]
  push_cast
  congr 1
  · congr 1
    ring
  · ring

end
end ChenSections.UpperSupportProof
