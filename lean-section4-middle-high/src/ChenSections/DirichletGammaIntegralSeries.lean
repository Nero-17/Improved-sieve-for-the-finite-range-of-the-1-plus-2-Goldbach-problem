import ChenSections.UpperMassProofGamma
import Zeta23.WeilEF.FullLine

namespace ChenSections.DirichletGammaIntegral
noncomputable section

open Complex Set Filter MeasureTheory Zeta23
open scoped Topology FourierTransform

def rationalKernel (b t : ℝ) := b / (b^2+(t/2)^2)
def verticalDigamma (b t : ℝ) := (Complex.digamma ((b:ℂ)+I*(t/2:ℝ))).re
def correction (b : ℝ) (n : ℕ) (t : ℝ) := 1/((n:ℝ)+1) - rationalKernel ((n:ℝ)+1+b) t
def totalCorrection (b t : ℝ) := verticalDigamma b t + Real.eulerMascheroniConstant + rationalKernel b t

theorem kernel_nonnegative {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ rationalKernel b t := by
  unfold rationalKernel; positivity

theorem kernel_le {b : ℝ} (hb : 0 < b) (t : ℝ) : rationalKernel b t ≤ 1/b := by
  unfold rationalKernel
  apply (div_le_div_iff₀ (by positivity) hb).mpr
  nlinarith [sq_nonneg (t/2)]

theorem continuous_kernel {b : ℝ} (hb : 0 < b) : Continuous (rationalKernel b) := by
  have denominator : Continuous (fun t : ℝ => b ^ 2 + (t / 2) ^ 2) := by fun_prop
  unfold rationalKernel
  exact continuous_const.div denominator (fun t => (show 0 < b^2+(t/2)^2 by positivity).ne')

theorem correction_nonneg {b : ℝ} (hb : 0 < b) (n : ℕ) (t : ℝ) : 0 ≤ correction b n t := by
  apply sub_nonneg.mpr
  exact (kernel_le (by positivity) t).trans (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem correction_hasSum {b : ℝ} (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    HasSum (fun n => correction b n t) (totalCorrection b t) := by
  have hs := (MuFields.summable_re_terms hb hb' (t/2)).hasSum
  have h := MuFields.re_digamma_vertical hb hb' (t/2)
  unfold totalCorrection verticalDigamma correction rationalKernel
  rw [h]
  convert hs using 1
  ring

private def growthConstant (b : ℝ) := 5 + (1/(12*b^2) + |Real.eulerMascheroniConstant| + 1/b)

theorem totalCorrection_le {b : ℝ} (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    totalCorrection b t ≤ growthConstant b * (1+t^2)^(1/4:ℝ) := by
  let w : ℂ := (b:ℂ)+I*(t/2:ℝ)
  have hwr : w.re = b := by simp [w]
  have hwi : w.im = t/2 := by simp [w]
  have hwp : 0 < w.re := hwr ▸ hb
  have hpsi := GammaEstimate.digamma_re_upper hwp
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rw [hwr,hwi,abs_of_pos hb,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hn
  have hlog := Real.log_le_log (norm_pos_iff.mpr (show w≠0 from fun h => by simp [h] at hwp))
    (show ‖w‖ ≤ 2+|t| by linarith [abs_nonneg t])
  have hquarter := WeilEF.log_two_add_le (abs_nonneg t)
  rw [sq_abs] at hquarter
  rw [hwr] at hpsi
  have hB : 0 ≤ 1/(12*b^2) + |Real.eulerMascheroniConstant| + 1/b := by positivity
  have hone : 1 ≤ (1+t^2)^(1/4:ℝ) := Real.one_le_rpow (by nlinarith [sq_nonneg t]) (by norm_num)
  unfold totalCorrection verticalDigamma growthConstant
  change w.digamma.re + _ + _ ≤ _
  nlinarith only [hpsi, hlog, hquarter, le_abs_self Real.eulerMascheroniConstant, kernel_le hb t,
    mul_le_mul_of_nonneg_left hone hB]

theorem continuous_totalCorrection {b : ℝ} (hb : 0 < b) : Continuous (totalCorrection b) := by
  have line : Continuous (fun t : ℝ => (b : ℂ) + I * (t / 2 : ℝ)) := by fun_prop
  have digamma : Continuous (fun t : ℝ => Complex.digamma ((b : ℂ) + I * (t / 2 : ℝ))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (GammaEstimate.digamma_analyticAt (w := (b : ℂ) + I * (t / 2 : ℝ))
      (by simpa using hb)).continuousAt.comp
        (f := fun r : ℝ => (b : ℂ) + I * (r / 2 : ℝ)) line.continuousAt
  have realPart : Continuous (fun t : ℝ => (Complex.digamma ((b : ℂ) + I * (t / 2 : ℝ))).re) :=
    Complex.continuous_re.comp digamma
  unfold totalCorrection verticalDigamma
  exact (realPart.add continuous_const).add (continuous_kernel hb)

theorem integrable_transform_of_decay {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ}
    (hc : ∀ t, ‖F t‖ ≤ C/(1+t^2)) : Integrable F := by
  have h := (integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume)
    (by rw [Module.finrank_self]; norm_num : (Module.finrank ℝ ℝ:ℝ) < 2)).const_mul C
  apply h.mono' hF.aestronglyMeasurable
  exact ae_of_all _ (fun t => by simpa [Real.norm_eq_abs, sq_abs, div_eq_mul_inv,Real.rpow_neg_one] using hc t)

theorem integrable_correction_majorant {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ}
    (hc : ∀ t, ‖F t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    Integrable (fun t : ℝ => ‖F t‖ * totalCorrection b t) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
  have H := (integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume)
    (by rw [Module.finrank_self]; norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2)).const_mul (C*growthConstant b)
  refine H.mono' (hF.norm.mul (continuous_totalCorrection hb)).aestronglyMeasurable (ae_of_all _ ?_)
  intro t
  have ht : 0 ≤ totalCorrection b t := (correction_hasSum hb hb' t).nonneg (fun n => correction_nonneg hb n t)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) ht),Real.norm_eq_abs,sq_abs]
  have hq : 0 < 1+t^2 := by positivity
  have e : (1+t^2)^(-(3/2:ℝ)/2)=(1+t^2)^(1/4:ℝ)/(1+t^2) := by
    rw [show (-(3/2:ℝ)/2)=(1/4:ℝ)-1 by norm_num, Real.rpow_sub hq, Real.rpow_one]
  calc
    _ ≤ (C/(1+t^2))*(growthConstant b*(1+t^2)^(1/4:ℝ)) :=
      mul_le_mul (hc t) (totalCorrection_le hb hb' t) ht (by positivity)
    _ = _ := by rw [e]; ring

theorem integrated_correction {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ}
    (hc : ∀ t, ‖F t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    HasSum (fun n : ℕ => ∫ t : ℝ, F t * (correction b n t:ℂ)) (∫ t : ℝ, F t * (totalCorrection b t:ℂ)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
  have hcont (n : ℕ) : Continuous (correction b n) :=
    continuous_const.sub (continuous_kernel (b := (n : ℝ) + 1 + b) (by positivity))
  have hbound := integrable_correction_majorant hF hc hb hb'
  apply hasSum_integral_of_dominated_convergence (fun n t => ‖F t‖ * correction b n t)
  · exact fun n => (hF.mul (Complex.continuous_ofReal.comp (hcont n))).aestronglyMeasurable
  · exact fun n => ae_of_all _ (fun t => by simp [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (correction_nonneg hb n t)])
  · exact ae_of_all _ (fun t => ((correction_hasSum hb hb' t).mul_left ‖F t‖).summable)
  · simpa only [fun t => ((correction_hasSum hb hb' t).mul_left ‖F t‖).tsum_eq] using hbound
  · exact ae_of_all _ (fun t => (((correction_hasSum hb hb' t).map Complex.ofRealCLM
      Complex.continuous_ofReal).mul_left (F t)))

end
end ChenSections.DirichletGammaIntegral
