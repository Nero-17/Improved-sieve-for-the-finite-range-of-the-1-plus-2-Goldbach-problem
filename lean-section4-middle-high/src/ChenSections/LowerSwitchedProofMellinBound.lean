import ChenSections.LowerSwitchedProofMellin
import ChenSections.SharedAnalysis

/-! The sign of each shifted kernel is used before the triangle inequality.
This retains the unshifted Plancherel majorant on the critical line. -/

namespace ChenSections.LowerSwitchedProofMellinBound

open LowerSwitchedProofMellin Complex
noncomputable section

private def denominator (j : ℕ) (v : ℝ) : ℂ :=
  (critical v + (j:ℂ) + 1) * (critical v + (j:ℂ) + 2)

private theorem den_ne (j : ℕ) (v : ℝ) : denominator j v ≠ 0 := by
  unfold denominator
  apply mul_ne_zero <;> intro he <;> have hl := congrArg Complex.re he <;>
    simp [critical] at hl <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

private theorem den_re (j : ℕ) (v : ℝ) : (denominator j v).re =
    ((j:ℝ)+3/2)*((j:ℝ)+5/2)-v^2 := by
  norm_num [denominator,critical,Complex.mul_re]
  ring

private theorem den_im (j : ℕ) (v : ℝ) : (denominator j v).im = (2*(j:ℝ)+4)*v := by
  norm_num [denominator,critical,Complex.mul_im]
  ring

private theorem den_reflection (j : ℕ) (hj : j ≤ 4) (v : ℝ) :
    ‖denominator j v - 2 * denominator 0 v‖ ≤ ‖denominator j v‖ := by
  have h := SharedAnalysis.shiftedKernelNumerator_nonneg (j:ℝ) v (by positivity) (by exact_mod_cast hj)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm]
  norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,den_re,den_im]
  nlinarith only [h]

theorem reflected_kernel (j : ℕ) (hj : j ≤ 4) (v : ℝ) :
    ‖kernel 0 (critical v) - 2 * kernel j (critical v)‖ ≤ ‖kernel 0 (critical v)‖ := by
  have he : kernel 0 (critical v) - 2 * kernel j (critical v) =
      ((denominator j v-2*denominator 0 v)/denominator j v)*kernel 0 (critical v) := by
    change 1/denominator 0 v - 2*(1/denominator j v) = _ * (1/denominator 0 v)
    field_simp [den_ne]
  rw [he,norm_mul,norm_div]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (div_le_one (norm_pos_iff.mpr (den_ne _ _))).mpr (den_reflection j hj v)

/-- The Mellin transform of the manuscript's compact weight is bounded by
the absolute value of the unshifted beta kernel, with multiplicative constant one. -/
theorem transform_le_unshifted (v : ℝ) : ‖transform (critical v)‖ ≤ ‖kernel 0 (critical v)‖ := by
  let K := fun j => kernel j (critical v)
  let total : ℝ := 1/86+1/172+1/258+1/344
  let R := fun j => K 0 - 2*K j
  have hR (j) (hj : j ≤ 4) : ‖R j‖ ≤ ‖K 0‖ := reflected_kernel j hj v
  have he : transform (critical v) = ((1-total:ℝ):ℂ)*K 0 +
      ((1/86:ℝ):ℂ)*R 1 + ((1/172:ℝ):ℂ)*R 2 + ((1/258:ℝ):ℂ)*R 3 +
      ((1/344:ℝ):ℂ)*R 4 := by
    change (1:ℂ)*K 0 + ((-1/43:ℂ)*K 1 + ((-1/86:ℂ)*K 2 +
      ((-1/129:ℂ)*K 3 + ((-1/172:ℂ)*K 4+0)))) = _
    dsimp [R,total]
    push_cast
    ring
  have hstep (a : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : ‖z‖ ≤ ‖K 0‖) :
      ‖(a:ℂ)*z‖ ≤ a*‖K 0‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hz ha
  have hadd (a b c d e : ℂ) : ‖a+b+c+d+e‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖ := by
    linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,
      norm_add_le (a+b+c+d) e]
  calc
    ‖transform (critical v)‖ ≤ ‖((1-total:ℝ):ℂ)*K 0‖ + ‖((1/86:ℝ):ℂ)*R 1‖ +
        ‖((1/172:ℝ):ℂ)*R 2‖ + ‖((1/258:ℝ):ℂ)*R 3‖ + ‖((1/344:ℝ):ℂ)*R 4‖ := by
          rw [he]
          exact hadd _ _ _ _ _
    _ ≤ (1-total)*‖K 0‖ + (1/86)*‖K 0‖ + (1/172)*‖K 0‖ + (1/258)*‖K 0‖ +
        (1/344)*‖K 0‖ := by
          gcongr
          · exact hstep _ (by norm_num [total]) _ le_rfl
          · exact hstep _ (by norm_num) _ (hR _ (by decide))
          · exact hstep _ (by norm_num) _ (hR _ (by decide))
          · exact hstep _ (by norm_num) _ (hR _ (by decide))
          · exact hstep _ (by norm_num) _ (hR _ (by decide))
    _ = _ := by dsimp [total,K]; ring

end
end ChenSections.LowerSwitchedProofMellinBound
