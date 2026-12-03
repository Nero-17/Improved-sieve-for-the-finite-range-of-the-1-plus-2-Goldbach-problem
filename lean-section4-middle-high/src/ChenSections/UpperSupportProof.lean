import ChenSections.UpperSupportProofAbel
import ChenSections.UpperSupportProofModuli

namespace ChenSections.UpperSupportProof

noncomputable section
open MeasureTheory

private theorem log_twenty_three : (25/8:ℝ) ≤ Real.log 23 := by
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<23)).2
  by_contra! hh
  have h8 := pow_lt_pow_left₀ hh (by norm_num : (0:ℝ) ≤ 23) (by decide : 8 ≠ 0)
  have he : (Real.exp (25/8))^8 = (Real.exp 1)^25 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  rw [he] at h8
  have hbig : (Real.exp 1)^25 ≤ (2.72:ℝ)^25 := by
    gcongr
    linarith [Real.exp_one_lt_d9]
  norm_num at h8 hbig
  linarith

private theorem log_bounds (t : ℝ) (ht : 23 ≤ t) :
    0 < Real.log t ∧ 0 ≤ 1/Real.log t ∧ 1/Real.log t ≤ 0.32 := by
  have hl := log_twenty_three.trans (Real.log_le_log (by norm_num) ht)
  have hpos : 0 < Real.log t := by linarith
  exact ⟨hpos, one_div_nonneg.mpr hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩

private theorem rpow_div_natpow (x e : ℝ) (d : ℕ) (hx : 0 < x) :
    x^e/x^d = x^(e-d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub hx]

private theorem kernel_quarter (t : ℝ) (ht : 0 < t) :
    kernel t * t^(3/4:ℝ) = t^(-1/4:ℝ) / Real.log t := by
  calc
    _ = (t^(3/4:ℝ)/t^1)/Real.log t := by unfold kernel; ring
    _ = _ := by rw [rpow_div_natpow t _ 1 ht]; norm_num

private theorem kernelD_abs_envelope (t : ℝ) (ht : 23 ≤ t) :
    (-kernelD t) * (0.047*t^(3/2:ℝ)) ≤
      0.0621 * t^(-1/2:ℝ) / Real.log t := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hlog,_,hw⟩ := log_bounds t ht
  have hcoef : 0.047*(1+1/Real.log t) ≤ 0.0621 := by linarith
  calc
    _ = 0.047*(1+1/Real.log t)*(t^(3/2:ℝ)/t^2) / Real.log t := by unfold kernelD; ring
    _ = 0.047*(1+1/Real.log t)*t^(-1/2:ℝ) / Real.log t := by
      rw [rpow_div_natpow t _ 2 ht0]
      norm_num
    _ ≤ _ := by gcongr

private theorem kernelDD_envelope (e u t : ℝ) (hu : 23 ≤ u) (hut : u ≤ t)
    (herr : e ≤ 0.047*t^(3/2:ℝ)) :
    kernelDD t * e ≤ (0.1488 / Real.log u)*t^(-3/2:ℝ) := by
  have ht := hu.trans hut
  have ht0 : 0 < t := by linarith
  obtain ⟨htlog,hwn,hw⟩ := log_bounds t ht
  have hulog := (log_bounds u hu).1
  have hmono := Real.log_le_log (show 0<u by linarith) hut
  have hw2 := sq_le_sq₀ hwn (by norm_num : (0:ℝ) ≤ 0.32) |>.mpr hw
  have hcoef : 0.047*(2+3/Real.log t+2/(Real.log t)^2) ≤ 0.1488 := by
    rw [show 3/Real.log t = 3*(1/Real.log t) by ring,
      show 2/(Real.log t)^2 = 2*(1/Real.log t)^2 by ring]
    linarith
  have hpos : 0 ≤ kernelDD t := by unfold kernelDD; positivity
  calc
    _ ≤ kernelDD t * (0.047*t^(3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left herr hpos
    _ = (0.047*(2+3/Real.log t+2/(Real.log t)^2)/Real.log t)*
          (t^(3/2:ℝ)/t^3) := by unfold kernelDD; ring
    _ = (0.047*(2+3/Real.log t+2/(Real.log t)^2)/Real.log t)*t^(-3/2:ℝ) := by
      rw [rpow_div_natpow t _ 3 ht0]
      norm_num
    _ ≤ (0.1488 / Real.log t)*t^(-3/2:ℝ) := by gcongr
    _ ≤ _ := by gcongr

theorem kernelDD_integral_bound (e : ℝ → ℝ) (u v : ℝ) (hu : 23 ≤ u) (huv : u ≤ v)
    (hecont : ContinuousOn e (Set.Icc u v))
    (herr : ∀ x : ℝ, 18 ≤ x → e x ≤ 0.047*x^(3/2:ℝ)) :
    (∫ t in u..v, kernelDD t * e t) ≤
       0.2976 * u^(-1/2:ℝ)/Real.log u := by
  have hu1 : 1 < u := by linarith
  have hlog := (log_bounds u hu).1
  have hrpow : ContinuousOn (fun t : ℝ => t^(-3/2:ℝ)) (Set.Icc u v) := by
    fun_prop (disch := intro t ht; have hh := hu.trans ht.1; positivity)
  have hi := intervalIntegral.integral_mono_on (μ:=volume) huv
    (((kernelDD_cont u v hu1).mul hecont).intervalIntegrable_of_Icc huv)
    ((continuousOn_const.mul hrpow).intervalIntegrable_of_Icc huv)
    (fun t ht => kernelDD_envelope (e t) u t hu ht.1 (herr t (by linarith [ht.1])))
  have hn : (0:ℝ) ∉ Set.uIcc u v := by
    rw [Set.uIcc_of_le huv]
    intro h
    have h0 := h.1
    linarith
  have hr := integral_rpow (a:=u) (b:=v) (r:=(-3/2:ℝ))
    (Or.inr ⟨by norm_num,hn⟩)
  change (∫ t in u..v, kernelDD t*e t) ≤
    (∫ t in u..v, (0.1488/Real.log u)*t^(-3/2:ℝ)) at hi
  rw [intervalIntegral.integral_const_mul, hr] at hi
  norm_num at hi
  have hvp : 0 ≤ v^(-1/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have heq : (93/625/Real.log u)*((v^(-(1/2:ℝ))-u^(-(1/2:ℝ))) / (-(1/2))) =
      0.2976*u^(-1/2:ℝ)/Real.log u - 0.2976*v^(-1/2:ℝ)/Real.log u := by
    simp only [neg_div]
    ring
  rw [heq] at hi
  have hterm : 0 ≤ 0.2976*v^(-1/2:ℝ)/Real.log u := by positivity
  linarith only [hi,hterm]

theorem corrected_endpoint_bound (c x : ℝ) (hx : 23 ≤ x)
    (herr : ∀ w : ℝ, 18 ≤ w → |integratedError c w| ≤ 0.047*w^(3/2:ℝ)) :
    -(0.44*x^(-1/4:ℝ)+0.0621*x^(-1/2:ℝ))/Real.log x ≤
      kernel x * slopeError x - kernelD x * integratedError c x ∧
    kernel x * slopeError x - kernelD x * integratedError c x ≤
      (0.48*x^(-1/4:ℝ)+0.0621*x^(-1/2:ℝ))/Real.log x := by
  have hlog := (log_bounds x hx).1
  have hx0 : 0 < x := by linarith
  have hk : 0 ≤ kernel x := by unfold kernel; positivity
  have hd : 0 ≤ -kernelD x := by
    simp only [kernelD, neg_div, neg_neg]
    positivity
  have hs := left_slope_bounds c herr x hx
  have hlow := mul_le_mul_of_nonneg_left hs.1.le hk
  have hhigh := mul_le_mul_of_nonneg_left hs.2.le hk
  have hq := kernel_quarter x hx0
  have hh := abs_le.mp (herr x (by linarith))
  have hlo := mul_le_mul_of_nonneg_left hh.1 hd
  have hhi := mul_le_mul_of_nonneg_left hh.2 hd
  have hen := kernelD_abs_envelope x hx
  simp only [div_eq_mul_inv] at hq hlow hhigh hlo hhi hen ⊢
  constructor <;> linarith only [hq,hlow,hhigh,hlo,hhi,hen]

/-- Complete half-open weighted prime-power bound from the single
integrated explicit-formula input. -/
theorem mangoldt_harmonic_interval (hpsi : IntegratedPsiBound)
    (u v : ℝ) (hu : 23 ≤ u) (huv : u ≤ v) :
    weightedMangoldt u v - Real.log (Real.log v / Real.log u) ≤ harmonicErrorBudget u v := by
  obtain ⟨c,herr⟩ := hpsi
  have eu := (corrected_endpoint_bound c u hu herr).1
  have ev := (corrected_endpoint_bound c v (hu.trans huv) herr).2
  have hecont : ContinuousOn (integratedError c) (Set.Icc u v) := by
    unfold integratedError
    apply (integratedPsi_cont u v).sub
    fun_prop
  have hi := kernelDD_integral_bound _ u v hu huv hecont
    (fun t ht => (abs_le.mp (herr t ht)).2)
  have hu0 : 0 ≤ u^(-1/2:ℝ)/Real.log u :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (log_bounds u hu).1.le
  have hv0 : 0 ≤ v^(-1/2:ℝ)/Real.log v :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (log_bounds v (hu.trans huv)).1.le
  rw [twice_partial_summation c u v (by linarith) huv]
  unfold harmonicErrorBudget
  simp only [div_eq_mul_inv] at eu ev hi hu0 hv0 ⊢
  linarith only [eu,ev,hi,hu0,hv0]

theorem prime_harmonic_interval (hpsi : IntegratedPsiBound)
    (u v : ℝ) (hu : 23 ≤ u) (huv : u ≤ v) :
    (∑ p ∈ primeInterval u v, 1/(p:ℝ)) ≤
      Real.log (Real.log v / Real.log u) + harmonicErrorBudget u v := by
  linarith only [prime_harmonic_le_mangoldt u v (by linarith),
    mangoldt_harmonic_interval hpsi u v hu huv]

theorem tail_prod (hpsi : IntegratedPsiBound) : TailPrimeProductEstimate := by
  intro u v hu huv
  exact prime_product_from_mangoldt u v hu (mangoldt_harmonic_interval hpsi u v hu huv.le)

end
end ChenSections.UpperSupportProof
