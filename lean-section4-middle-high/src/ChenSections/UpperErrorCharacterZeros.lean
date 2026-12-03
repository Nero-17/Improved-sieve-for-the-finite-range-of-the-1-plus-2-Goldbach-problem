import ChenSections.UpperErrorTernary.ZeroCount

namespace ChenSections.UpperErrorCharacterZeros

open Finset Complex Real Metric
open scoped Classical
noncomputable section

/-- The explicit Jensen disc about 2+iT covers the entire unit segment of the
critical line, including both endpoints. -/
theorem unit_window_in_disc (T : ℝ) {ρ : ℂ} (hρ : ρ.re = 1/2) (ht : |ρ.im-T| ≤ 1/2) :
    ρ ∈ closedBall ((2:ℂ)+T*I) |(1.6:ℝ)| := by
  rw [mem_closedBall,dist_eq_norm,abs_of_pos (by norm_num)]
  have hs := Complex.sq_norm (ρ-((2:ℂ)+T*I))
  simp only [normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,mul_one,
    sub_zero,add_zero,zero_add,Complex.re_ofNat,Complex.im_ofNat,hρ] at hs
  have hb := sq_le_sq.mpr (ht.trans_eq (abs_of_pos (by norm_num : (0:ℝ)<1/2)).symm)
  nlinarith

/-- Actual analytic multiplicities on any finite piece of a unit critical-line
window obey the explicit Jensen bound, uniformly in conductor and height. -/
theorem window_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (T : ℝ) (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re = 1/2 ∧ |ρ.im-T|≤1/2) :
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ) ≤
      (Real.log ((q:ℝ)+1)+Real.log (|T|+4)+4.04)/0.1978 := by
  classical
  let B := closedBall ((2:ℂ)+T*I) |(1.6:ℝ)|
  let D := MeromorphicOn.divisor χ.LFunction B
  have han : AnalyticOnNhd ℂ χ.LFunction B := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hD (ρ : ℂ) (hρ : ρ ∈ F) : D ρ = ((analyticOrderAt χ.LFunction ρ).toNat:ℤ) := by
    rw [show D ρ = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply han
      (unit_window_in_disc T (hF ρ hρ).1 (hF ρ hρ).2)]
    cases analyticOrderAt χ.LFunction ρ using ENat.recTopCoe <;> simp
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  let S := F ∪ hfin.toFinset
  have htotal : (∑ᶠ z, D z) = ∑ z ∈ S, D z := by
    apply finsum_eq_sum_of_support_subset
    intro z hz
    exact mem_union_right _ (hfin.mem_toFinset.mpr hz)
  have hm : ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℤ) ≤ ∑ᶠ z, D z := by
    rw [htotal,← sum_congr rfl hD]
    apply sum_le_sum_of_subset_of_nonneg (subset_union_left : F ⊆ S)
    intro i _ _
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg han i
  have hh := TernaryGoldbach.Explicit.zero_count_disc hχ T
  apply le_trans _ hh
  exact_mod_cast hm

end
end ChenSections.UpperErrorCharacterZeros
