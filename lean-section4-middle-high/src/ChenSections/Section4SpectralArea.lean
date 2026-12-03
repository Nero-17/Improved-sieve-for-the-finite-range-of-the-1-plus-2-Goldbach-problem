import ChenSections.Section4SpectralWindow
import ChenSections.LowerSwitchedProofEnvelopeIntegrals

namespace ChenSections.Section4Spectrum.Window
open MeasureTheory Set Complex LowerSwitchedProofFourier
open scoped Interval
noncomputable section

theorem weight_nonneg (W : Window) (u : ℝ) : 0 ≤ W.weight u := by
  by_cases h : u ≤ W.left
  · simp [weight,W.left_zero h]
  · exact div_nonneg (le_max_left _ _) (W.positive.trans (lt_of_not_ge h)).le

def area (W : Window) : ℝ :=
  Real.log (W.last/W.first) + W.right/(W.right-W.last)*Real.log (W.right/W.last) -
    W.left/(W.first-W.left)*Real.log (W.first/W.left)

private theorem reciprocal_affine_integral {a b : ℝ} (ha : 0<a) (hab : a≤b) (x y : ℝ) :
    (∫ u in a..b, x+y/u) = (b-a)*x+y*Real.log (b/a) := by
  have hc : ContinuousOn (fun u : ℝ => 1/u) (uIcc a b) := by
    apply continuousOn_const.div continuousOn_id
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact (ha.trans_le hu.1).ne'
  have he : (fun u : ℝ => x+y/u) = fun u => x + y*(1/u) := by funext u; ring
  have hm : IntervalIntegrable (fun u : ℝ => y*(1/u)) volume a b :=
    (show ContinuousOn (fun u : ℝ => y*(1/u)) (uIcc a b) from continuousOn_const.mul hc).intervalIntegrable
  rw [he,intervalIntegral.integral_add (f:=fun _ : ℝ => x) (g:=fun u : ℝ => y*(1/u))
    intervalIntegrable_const hm,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,(LowerSwitchedProofEnvelopeIntegrals.four_integrals ha ha hab).1]
  simp

theorem integral_weight (W : Window) : (∫ u : ℝ, W.weight u) = W.area := by
  have hc := W.continuous_weight
  have hall := W.lower.le.trans (W.plateau.trans W.upper.le)
  have he : (∫ u : ℝ, W.weight u) = ∫ u in W.left..W.right, W.weight u := by
    rw [intervalIntegral.integral_of_le hall]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    change ¬ (W.left < u ∧ u ≤ W.right) at hu
    rcases not_and_or.mp hu with h | h
    · simp [weight,W.left_zero (le_of_not_gt h)]
    · simp [weight,W.right_zero (le_of_not_ge h)]
  have hp (a b x y : ℝ) (ha : 0<a) (hab : a≤b)
      (h : ∀ u ∈ Icc a b, W.weight u=x+y/u) :
      (∫ u in a..b, W.weight u) = (b-a)*x+y*Real.log (b/a) := by
    rw [← reciprocal_affine_integral ha hab]
    exact intervalIntegral.integral_congr (fun u hu => h u (uIcc_of_le hab ▸ hu))
  rw [he,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable W.left W.last)
        (hc.intervalIntegrable W.last W.right),
    ←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable W.left W.first)
        (hc.intervalIntegrable W.first W.last),
    hp _ _ _ _ W.positive W.lower.le (fun _ => W.rising),
    hp _ _ _ _ (W.positive.trans W.lower) W.plateau (fun _ => W.flat),
    hp _ _ _ _ ((W.positive.trans W.lower).trans_le W.plateau) W.upper.le (fun _ => W.falling)]
  unfold area
  field_simp [sub_ne_zero.mpr W.lower.ne',sub_ne_zero.mpr W.upper.ne'] <;> ring

theorem test_norm (W : Window) (τ u : ℝ) : ‖W.test τ u‖ = W.weight u := by
  simp [test,phase_norm,abs_of_nonneg (W.weight_nonneg u)]

theorem area_le_log (W : Window) : W.area ≤ Real.log (W.right/W.left) := by
  have hab := W.lower.le.trans (W.plateau.trans W.upper.le)
  have hsub : (∫ u in W.left..W.right, W.weight u) = ∫ u : ℝ, W.weight u := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    change ¬ (W.left < u ∧ u ≤ W.right) at hu
    rcases not_and_or.mp hu with h | h
    · simp [weight,W.left_zero (le_of_not_gt h)]
    · simp [weight,W.right_zero (le_of_not_ge h)]
  have hc : ContinuousOn (fun u : ℝ => 1/u) (uIcc W.left W.right) := by
    apply continuousOn_const.div continuousOn_id
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact (W.positive.trans_le hu.1).ne'
  rw [←W.integral_weight,←hsub,
    ← (LowerSwitchedProofEnvelopeIntegrals.four_integrals W.positive W.positive hab).1]
  apply intervalIntegral.integral_mono_on hab (W.continuous_weight.intervalIntegrable _ _)
    hc.intervalIntegrable
  intro u hu
  exact div_le_div_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
    (W.positive.le.trans hu.1)

theorem transform_area (W : Window) (v : ℝ) : ‖W.transform v‖ ≤ W.area := by
  rw [← W.integral_weight]
  unfold transform
  simpa only [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (W.weight_nonneg _)] using
    norm_integral_le_integral_norm (fun u : ℝ => (W.weight u:ℂ)*phase v u)

theorem area_le_chord (W : Window) :
    W.area ≤ (W.right^2-W.left^2)/(2*W.left*W.right) := by
  have hab := W.lower.le.trans (W.plateau.trans W.upper.le)
  have hb := W.positive.trans_le hab
  have hc : ContinuousOn (fun u : ℝ => 1/u) (uIcc W.left W.right) := by
    apply continuousOn_const.div continuousOn_id
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact (W.positive.trans_le hu.1).ne'
  have hg : Continuous (fun u : ℝ => (W.right+W.left-u)/(W.left*W.right)) := by fun_prop
  have hop := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable (μ:=volume))
    (hg.intervalIntegrable _ _) (fun u hu => show 1/u ≤ (W.right+W.left-u)/(W.left*W.right) from
      (div_le_div_iff₀ (W.positive.trans_le hu.1) (mul_pos W.positive hb)).mpr
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)]))
  rw [(LowerSwitchedProofEnvelopeIntegrals.four_integrals W.positive W.positive hab).1] at hop
  have hder (u : ℝ) (_ : u ∈ uIcc W.left W.right) : HasDerivAt
      (fun v : ℝ => ((W.right+W.left)*v-v^2/2)/(W.left*W.right))
      ((W.right+W.left-u)/(W.left*W.right)) u := by
    convert ((((hasDerivAt_id u).const_mul (W.right+W.left)).sub
      (((hasDerivAt_id u).pow 2).div_const 2)).div_const (W.left*W.right)) using 1 <;>
      first | rfl | simp | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hg.intervalIntegrable _ _)] at hop
  refine (W.area_le_log.trans hop).trans_eq ?_
  field_simp [W.positive.ne',hb.ne'] <;> ring

end
end ChenSections.Section4Spectrum.Window
