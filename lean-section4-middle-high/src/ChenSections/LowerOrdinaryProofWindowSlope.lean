import ChenSections.DirichletLaplaceKernel

namespace ChenSections.LowerOrdinaryProof
open DirichletLaplaceKernel
noncomputable section

theorem exp_change_le (t : ℝ) : |Real.exp t-1| ≤ |t| *Real.exp |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht))]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add] at h
    simp at h
    linarith
  · have hn : t ≤ 0 := le_of_not_ge ht
    rw [abs_of_nonpos hn, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hn))]
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hn)) (neg_nonneg.mpr hn)
    linarith [Real.add_one_le_exp t]

theorem window_change_le {x : ℝ} (hx : 1 ≤ x) (u : ℝ) :
    ‖leftWeight (3/2) x 0 - leftWeight (3/2) x u‖ ≤ 3*x*|u| *Real.exp ((3/2)*|u|) := by
  let M := max (x-Real.exp u) 0
  have hm : 0 ≤ M := le_max_right _ _
  have hm' : M ≤ x := max_le (sub_le_self _ (Real.exp_pos u).le) (by linarith)
  have hcut : |M-(x-1)| ≤ |Real.exp u-1| := by
    by_cases h : Real.exp u ≤ x
    · dsimp [M]; rw [max_eq_left (sub_nonneg.mpr h), show x-Real.exp u-(x-1) = -(Real.exp u-1) by ring,abs_neg]
    · have hh := le_of_not_ge h
      dsimp [M]; rw [max_eq_right (sub_nonpos.mpr hh),zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr (hx.trans hh))]
      linarith
  have hhalf : |(3/2:ℝ)*u| = (3/2)*|u| := by rw [abs_mul]; norm_num
  have hlarge : Real.exp |u| ≤ Real.exp ((3/2)*|u|) := Real.exp_le_exp.mpr (by linarith [abs_nonneg u])
  have h₁ := exp_change_le ((3/2)*u)
  rw [hhalf] at h₁
  have h₂ := (hcut.trans (exp_change_le u)).trans (mul_le_mul_of_nonneg_left hlarge (abs_nonneg u))
  have he : leftWeight (3/2) x 0 - leftWeight (3/2) x u =
      (((x-1)-Real.exp ((3/2)*u)*M : ℝ):ℂ) := by
    simp [leftWeight,M,max_eq_left (sub_nonneg.mpr hx)]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  have he' : Real.exp ((3/2)*u)*M - (x-1) = (Real.exp ((3/2)*u)-1)*M + (M-(x-1)) := by ring
  rw [he']
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hm]
  have hp := mul_le_mul h₁ hm' hm (by positivity)
  nlinarith only [hp,h₂,mul_nonneg (sub_nonneg.mpr hx) (mul_nonneg (abs_nonneg u)
    (Real.exp_pos ((3/2)*|u|)).le),mul_nonneg (abs_nonneg u) (Real.exp_pos ((3/2)*|u|)).le]

end
end ChenSections.LowerOrdinaryProof
