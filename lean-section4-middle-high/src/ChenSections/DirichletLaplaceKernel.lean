import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Zeta23.Poisson.PaperFT

namespace ChenSections.DirichletLaplaceKernel

open Complex MeasureTheory Set

noncomputable section

def leftWeight (a x u : ℝ) : ℂ := (Real.exp (a * u) * max (x - Real.exp u) 0 : ℝ)

def evenWeight (a u : ℝ) : ℂ := (Real.exp (-a * |u|) : ℝ)

private theorem exp_log_power {x : ℝ} (hx : 0 < x) (s : ℂ) :
    Complex.exp (s * Real.log x) = (x : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]

theorem leftWeight_transform {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (t : ℝ) :
    Zeta23.paperFT (leftWeight a x) (t : ℂ) =
      (x : ℂ) ^ ((a : ℂ) + I * t + 1) / (((a : ℂ) + I * t) * ((a : ℂ) + I * t + 1)) := by
  let s : ℂ := (a : ℂ) + I * t
  have hs : 0 < s.re := by simpa [s] using ha
  have hnext : 0 < (s+1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hpoint : (fun u : ℝ => leftWeight a x u * Complex.exp (I * (t : ℂ) * u)) =
      (Iic (Real.log x)).indicator (fun u : ℝ =>
        (x : ℂ) * Complex.exp (s*u) - Complex.exp ((s+1)*u)) := by
    funext u
    by_cases hu : u ≤ Real.log x
    · have hxu : Real.exp u ≤ x := by
        simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr hu
      simp only [Set.indicator_of_mem (show u ∈ Iic (Real.log x) from hu), leftWeight,
        max_eq_left (sub_nonneg.mpr hxu), Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp]
      change Complex.exp ((a : ℂ) * u) * ((x : ℂ) - Complex.exp (u : ℂ)) *
        Complex.exp (I * t * u) = _
      rw [show s * (u : ℂ) = (a : ℂ) * u + I*t*u by dsimp [s]; ring,
        show (s+1) * (u : ℂ) = (a : ℂ) * u + I*t*u + u by dsimp [s]; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_add]
      ring
    · have hxu : x ≤ Real.exp u := by
        simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge hu))
      simp [Set.indicator_of_notMem (show u ∉ Iic (Real.log x) from hu), leftWeight,
        max_eq_right (sub_nonpos.mpr hxu)]
  unfold Zeta23.paperFT
  rw [hpoint, integral_indicator measurableSet_Iic]
  have hint (z : ℂ) (hz : 0 < z.re) :
      IntegrableOn (fun u : ℝ => Complex.exp (z*u)) (Iic (Real.log x)) :=
    integrableOn_exp_mul_complex_Iic hz _
  rw [integral_sub ((hint s hs).const_mul _) (hint (s+1) hnext), integral_const_mul,
    integral_exp_mul_complex_Iic hs, integral_exp_mul_complex_Iic hnext,
    exp_log_power hx, exp_log_power hx]
  have hbase : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hsucc : (x : ℂ) * (x : ℂ)^s = (x : ℂ)^(s+1) := by
    rw [Complex.cpow_add s 1 hbase, Complex.cpow_one, mul_comm]
  rw [← mul_div_assoc, hsucc]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs1 : s+1 ≠ 0 := fun h => by simp [h] at hnext
  change (x : ℂ) ^ (s+1)/s - (x : ℂ) ^ (s+1)/(s+1) = (x : ℂ) ^ (s+1)/(s*(s+1))
  field_simp [hs0, hs1]
  ring

theorem evenWeight_transform {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Zeta23.paperFT (evenWeight a) (t : ℂ) =
      1 / ((a : ℂ) + I*t) + 1 / ((a : ℂ) - I*t) := by
  have hpos : 0 < ((a : ℂ) + I*t).re := by simpa using ha
  have hneg : ((-(a : ℂ)) + I*t).re < 0 := by simpa using neg_neg_of_pos ha
  have hleft (u : ℝ) (hu : u ∈ Iic (0 : ℝ)) :
      evenWeight a u * Complex.exp (I * (t : ℂ) * u) = Complex.exp (((a : ℂ) + I*t)*u) := by
    have hu' : u ≤ 0 := hu
    rw [evenWeight, abs_of_nonpos hu', Complex.ofReal_exp, add_mul, Complex.exp_add]
    congr 2
    push_cast
    ring
  have hright (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      evenWeight a u * Complex.exp (I * (t : ℂ) * u) = Complex.exp ((-(a : ℂ) + I*t)*u) := by
    have hu' : 0 ≤ u := le_of_lt hu
    rw [evenWeight, abs_of_nonneg hu', Complex.ofReal_exp, add_mul, Complex.exp_add]
    push_cast
    rfl
  have hIic : IntegrableOn (fun u : ℝ => evenWeight a u * Complex.exp (I * (t : ℂ) * u)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hpos 0).congr_fun (fun u hu => (hleft u hu).symm) measurableSet_Iic
  have hIoi : IntegrableOn (fun u : ℝ => evenWeight a u * Complex.exp (I * (t : ℂ) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hneg 0).congr_fun (fun u hu => (hright u hu).symm) measurableSet_Ioi
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := by
    rw [Set.disjoint_left]
    intro u hu hv
    exact (not_lt_of_ge (show u ≤ 0 from hu)) (show 0 < u from hv)
  unfold Zeta23.paperFT
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj measurableSet_Ioi hIic hIoi,
    setIntegral_congr_fun measurableSet_Iic hleft, setIntegral_congr_fun measurableSet_Ioi hright,
    integral_exp_mul_complex_Iic hpos, integral_exp_mul_complex_Ioi hneg]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show -(a : ℂ) + I*t = -((a : ℂ)-I*t) by ring, div_neg, neg_div, neg_neg]

theorem leftWeight_integrable {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Integrable (leftWeight a x) := by
  have hmajor : Integrable
      ((Iic (Real.log x)).indicator (fun u : ℝ => x * Real.exp (a*u))) :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      ((integrableOn_exp_mul_Iic ha _).const_mul x)
  have hc : Continuous (leftWeight a x) := by unfold leftWeight; fun_prop
  apply hmajor.mono' hc.aestronglyMeasurable
  filter_upwards with u
  have hnonneg : 0 ≤ Real.exp (a*u) * max (x-Real.exp u) 0 := by positivity
  rw [leftWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  by_cases hu : u ≤ Real.log x
  · rw [Set.indicator_of_mem (show u ∈ Iic (Real.log x) from hu)]
    rw [mul_comm x]
    exact mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (Real.exp_pos u).le) hx.le) (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem (show u ∉ Iic (Real.log x) from hu)]
    have hxu : x ≤ Real.exp u := by
      simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge hu))
    simp [max_eq_right (sub_nonpos.mpr hxu)]

theorem leftWeight_transform_bound {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (t : ℝ) :
    ‖Zeta23.paperFT (leftWeight a x) (t : ℂ)‖ ≤ (x ^ (a+1) / min 1 a) / (1+t^2) := by
  have hmin : 0 < min (1 : ℝ) a := lt_min (by norm_num) ha
  have hminOne : min (1 : ℝ) a ≤ 1 := min_le_left _ _
  have hminA : min (1 : ℝ) a ≤ a := min_le_right _ _
  have hsum : 0 ≤ 1 + t^2 := by positivity
  have hA : (min (1 : ℝ) a * Real.sqrt (1+t^2))^2 ≤ ‖(a : ℂ) + I*t‖^2 := by
    rw [mul_pow, Real.sq_sqrt hsum, Complex.sq_norm, Complex.normSq_apply]
    norm_num [pow_two]
    have hminsq : min (1 : ℝ) a * min 1 a ≤ 1 := by nlinarith
    have hA2 : min (1 : ℝ) a * min 1 a ≤ a*a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hminsq (sq_nonneg t)]
  have hB : (Real.sqrt (1+t^2))^2 ≤ ‖(a : ℂ) + I*t + 1‖^2 := by
    rw [Real.sq_sqrt hsum, Complex.sq_norm, Complex.normSq_apply]
    norm_num [pow_two]
    nlinarith
  have hA' : min 1 a * Real.sqrt (1+t^2) ≤ ‖(a : ℂ) + I*t‖ := by
    nlinarith [norm_nonneg ((a : ℂ) + I*t), Real.sqrt_nonneg (1+t^2)]
  have hB' : Real.sqrt (1+t^2) ≤ ‖(a : ℂ) + I*t + 1‖ := by
    nlinarith [norm_nonneg ((a : ℂ) + I*t+1), Real.sqrt_nonneg (1+t^2)]
  have hmul := mul_le_mul hA' hB' (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [mul_assoc, Real.mul_self_sqrt hsum] at hmul
  rw [leftWeight_transform ha hx, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hreal : (((a : ℂ) + I*t + 1)).re = a+1 := by simp [Complex.add_re]
  rw [hreal, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul

theorem leftWeight_transform_decay {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∃ c : ℝ, ∀ t : ℝ, ‖Zeta23.paperFT (leftWeight a x) (t : ℂ)‖ ≤ c / (1+t^2) :=
  ⟨_, leftWeight_transform_bound ha hx⟩

theorem evenWeight_transform_real {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Zeta23.paperFT (evenWeight a) (t : ℂ) = ((2*a / (a^2+t^2):ℝ):ℂ) := by
  have hmul : ((a : ℂ) + I*t)*((a : ℂ)-I*t) = ((a^2+t^2 : ℝ):ℂ) := by
    push_cast
    linear_combination -((t : ℂ)^2) * Complex.I_sq
  have hprod : ((a : ℂ) + I*t)*((a : ℂ)-I*t) ≠ 0 := by
    rw [hmul]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [evenWeight_transform ha]
  calc
    _ = (((a : ℂ) - I*t) + ((a : ℂ) + I*t)) /
        (((a : ℂ) + I*t)*((a : ℂ)-I*t)) := by
      field_simp [left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod]
    _ = _ := by
      rw [hmul]
      push_cast
      ring

end
end ChenSections.DirichletLaplaceKernel
