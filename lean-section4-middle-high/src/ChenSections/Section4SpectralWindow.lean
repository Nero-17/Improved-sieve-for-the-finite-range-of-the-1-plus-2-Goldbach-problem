import ChenSections.LowerSwitchedProofFourierPieces
import ChenSections.DirichletWindowFormula

namespace ChenSections.Section4Spectrum
open Complex MeasureTheory Set Filter Zeta23 Zeta23.ThmE
open LowerSwitchedProofFourier LowerSwitchedProofFourierPieces
open scoped Topology Interval
noncomputable section

/-- The plateau may have zero length. Its two linear ramps have independent widths. -/
structure Window where
  left : ℝ
  first : ℝ
  last : ℝ
  right : ℝ
  positive : 0 < left
  lower : left < first
  plateau : first ≤ last
  upper : last < right

namespace Window
variable (W : Window)

def ramp (u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u-W.left)/(W.first-W.left)) ((W.right-u)/(W.right-W.last))))

def weight (u : ℝ) : ℝ := W.ramp u / u

theorem left_zero {u : ℝ} (hu : u ≤ W.left) : W.ramp u = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr W.lower.le)))

theorem right_zero {u : ℝ} (hu : W.right ≤ u) : W.ramp u = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr W.upper.le)))

theorem rising {u : ℝ} (hu : u ∈ Icc W.left W.first) :
    W.weight u = 1/(W.first-W.left)+(-W.left/(W.first-W.left))/u := by
  have hr : (u-W.left)/(W.first-W.left) ≤ 1 :=
    (div_le_one (sub_pos.mpr W.lower)).2 (sub_le_sub_right hu.2 _)
  have hf : 1 ≤ (W.right-u)/(W.right-W.last) :=
    (one_le_div (sub_pos.mpr W.upper)).2 (sub_le_sub_left (hu.2.trans W.plateau) _)
  have hp : 0 < u := W.positive.trans_le hu.1
  rw [weight,ramp,min_eq_left (hr.trans hf),min_eq_right hr,
    max_eq_right (div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr W.lower.le))]
  field_simp [hp.ne',sub_ne_zero.mpr W.lower.ne'] <;> ring

theorem flat {u : ℝ} (hu : u ∈ Icc W.first W.last) : W.weight u = 0+1/u := by
  have hr : 1 ≤ (u-W.left)/(W.first-W.left) :=
    (one_le_div (sub_pos.mpr W.lower)).2 (sub_le_sub_right hu.1 _)
  have hf : 1 ≤ (W.right-u)/(W.right-W.last) :=
    (one_le_div (sub_pos.mpr W.upper)).2 (sub_le_sub_left hu.2 _)
  simp [weight,ramp,min_eq_left (le_min hr hf)]

theorem falling {u : ℝ} (hu : u ∈ Icc W.last W.right) :
    W.weight u = -1/(W.right-W.last)+(W.right/(W.right-W.last))/u := by
  have hr : 1 ≤ (u-W.left)/(W.first-W.left) :=
    (one_le_div (sub_pos.mpr W.lower)).2 (sub_le_sub_right (W.plateau.trans hu.1) _)
  have hf : (W.right-u)/(W.right-W.last) ≤ 1 :=
    (div_le_one (sub_pos.mpr W.upper)).2 (sub_le_sub_left hu.1 _)
  have hp : 0 < u := W.positive.trans_le (W.lower.le.trans (W.plateau.trans hu.1))
  rw [weight,ramp,min_eq_right (hf.trans hr),min_eq_right hf,
    max_eq_right (div_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr W.upper.le))]
  field_simp [hp.ne',sub_ne_zero.mpr W.upper.ne'] <;> ring

theorem continuous_weight : Continuous W.weight := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    have hz : W.weight =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [gt_mem_nhds W.positive] with x hx
      simp [weight,W.left_zero hx.le]
    exact (continuousAt_congr hz).mpr continuousAt_const
  · unfold weight ramp
    fun_prop (disch := first | assumption | exact sub_ne_zero.mpr W.lower.ne' | exact sub_ne_zero.mpr W.upper.ne')

def test (τ u : ℝ) : ℂ := (W.weight u : ℂ)*phase (-τ) u

theorem continuous_test (τ : ℝ) : Continuous (W.test τ) :=
  (continuous_ofReal.comp W.continuous_weight).mul (by unfold phase; fun_prop)

theorem compact_test (τ : ℝ) : HasCompactSupport (W.test τ) := by
  apply HasCompactSupport.intro (K:=Icc W.left W.right) isCompact_Icc
  intro u hu
  change ¬ (W.left ≤ u ∧ u ≤ W.right) at hu
  rcases not_and_or.mp hu with h | h
  · simp [test,weight,W.left_zero (le_of_not_ge h)]
  · simp [test,weight,W.right_zero (le_of_not_ge h)]

def transform (t : ℝ) : ℂ := ∫ u : ℝ, (W.weight u:ℂ)*phase t u

theorem transform_shift (τ t : ℝ) : paperFT (W.test τ) (t:ℂ) = W.transform (t-τ) := by
  unfold paperFT transform test phase
  congr 1
  funext u
  rw [mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem three_pieces (t : ℝ) :
    (I*(t:ℂ))*W.transform t =
      ((-W.left/(W.first-W.left):ℝ):ℂ)*inverseIntegral W.left W.first t +
      inverseIntegral W.first W.last t +
      ((W.right/(W.right-W.last):ℝ):ℂ)*inverseIntegral W.last W.right t := by
  let f := fun u : ℝ => (W.weight u:ℂ)*phase t u
  have hc : Continuous f := (continuous_ofReal.comp W.continuous_weight).mul (by unfold phase; fun_prop)
  have hsplit : W.transform t = (∫ u in W.left..W.first, f u) +
      (∫ u in W.first..W.last, f u)+(∫ u in W.last..W.right, f u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_of_le (W.lower.le.trans (W.plateau.trans W.upper.le))]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    change ¬ (W.left < u ∧ u ≤ W.right) at hu
    rcases not_and_or.mp hu with h | h
    · simp [f,weight,W.left_zero (le_of_not_gt h)]
    · simp [f,weight,W.right_zero (le_of_not_ge h)]
  have hp (a b x y : ℝ) (ha : 0 < a) (hab : a ≤ b)
      (hh : ∀ u ∈ Icc a b, W.weight u = x+y/u) :
      (I*(t:ℂ))*(∫ u in a..b, f u) =
        (W.weight b:ℂ)*phase t b-(W.weight a:ℂ)*phase t a+(y:ℂ)*inverseIntegral a b t := by
    rw [hh b ⟨hab,le_rfl⟩,hh a ⟨le_rfl,hab⟩,← affine_piece ha hab]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    simp [f,hh u hu]
  rw [hsplit,mul_add,mul_add,hp _ _ _ _ W.positive W.lower.le (fun _ => W.rising),
    hp _ _ _ _ (W.positive.trans W.lower) W.plateau (fun _ => W.flat),
    hp _ _ _ _ ((W.positive.trans W.lower).trans_le W.plateau) W.upper.le (fun _ => W.falling)]
  simp only [weight,W.left_zero le_rfl,W.right_zero le_rfl,zero_div,ofReal_zero,zero_mul,ofReal_one,one_mul]
  ring

end Window
end
end ChenSections.Section4Spectrum
