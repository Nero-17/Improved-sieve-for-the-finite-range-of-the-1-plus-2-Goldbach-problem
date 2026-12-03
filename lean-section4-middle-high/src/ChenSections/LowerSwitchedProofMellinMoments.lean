import ChenSections.LowerSwitchedProofMellinBound
import ChenSections.SharedMoments

/-! Integrated square of the affine logarithmic majorant for the two long columns. -/

namespace ChenSections.LowerSwitchedProofMellinMoments

open LowerSwitchedProofMellin LowerSwitchedProofMellinBound SharedMoments
open MeasureTheory Set Complex
noncomputable section

private theorem abs_even (v : ℝ) : mellinAbs |v| = mellinAbs v := by
  have he (b : ℝ) : ‖(((1/2:ℝ):ℂ)+(|v|:ℝ)*I+b)‖ = ‖(((1/2:ℝ):ℂ)+v*I+b)‖ := by
    rw [Complex.norm_def,Complex.norm_def]
    congr 1
    norm_num [Complex.normSq_apply]
  unfold mellinAbs
  simp only [norm_div,norm_mul]
  rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,he,he]

theorem integrable_abs {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x : ℝ => f |x|) := by
  have hr : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hl : IntegrableOn (fun x : ℝ => f |x|) (Iic 0) := by
    rw [←Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hr
  have h := hl.union hr
  simpa using h

def logMoment (j : ℕ) (v : ℝ) : ℝ := mellinAbs v * Real.log (4+|v|)^j

theorem integrable_logMoment (j : ℕ) : Integrable (logMoment j) := by
  have h := integrable_abs (mellinLogIntegrable j)
  change Integrable (fun v : ℝ => mellinAbs v * Real.log (4+|v|)^j)
  simpa only [abs_even] using h

def squareMajorant (a b : ℝ) (v : ℝ) : ℝ := mellinAbs v * (a+b*Real.log (4+|v|))^2

private theorem square_expansion (a b v : ℝ) :
    squareMajorant a b v = a^2*logMoment 0 v+(2*a*b)*logMoment 1 v+b^2*logMoment 2 v := by
  unfold squareMajorant logMoment
  ring

theorem integrable_square (a b : ℝ) : Integrable (squareMajorant a b) := by
  have h := ((((integrable_logMoment 0).const_mul (a^2)).add
    ((integrable_logMoment 1).const_mul (2*a*b))).add ((integrable_logMoment 2).const_mul (b^2)))
  change Integrable (fun x : ℝ => squareMajorant a b x)
  simp_rw [square_expansion]
  exact h

theorem integrated_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ v : ℝ, squareMajorant a b v)/(2*Real.pi) ≤
      0.255*a^2 + 1.022*a*b + 1.15*b^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := normalizedMellinMoments
  change (∫ v : ℝ, logMoment 0 v)/(2*Real.pi) < _ at h₀
  change (∫ v : ℝ, logMoment 1 v)/(2*Real.pi) < _ at h₁
  change (∫ v : ℝ, logMoment 2 v)/(2*Real.pi) < _ at h₂
  simp_rw [square_expansion]
  have hA := (integrable_logMoment 0).const_mul (a^2)
  have hB := (integrable_logMoment 1).const_mul (2*a*b)
  have hC := (integrable_logMoment 2).const_mul (b^2)
  have hAB : Integrable (fun v : ℝ => a^2*logMoment 0 v+2*a*b*logMoment 1 v) := hA.add hB
  rw [integral_add hAB hC,integral_add hA hB]
  simp only [integral_const_mul]
  have h0 := mul_le_mul_of_nonneg_left h₀.le (sq_nonneg a)
  have h1 := mul_le_mul_of_nonneg_left h₁.le (show 0 ≤ 2*a*b by positivity)
  have h2 := mul_le_mul_of_nonneg_left h₂.le (sq_nonneg b)
  convert add_le_add (add_le_add h0 h1) h2 using 1 <;> ring

/-- The same three numerical moments bound the actual transformed polynomial
weight, with unit multiplier. -/
theorem transformed_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ v : ℝ, ‖transform (critical v)‖ * (a+b*Real.log (4+|v|))^2)/(2*Real.pi) ≤
      0.255*a^2 + 1.022*a*b + 1.15*b^2 := by
  apply le_trans _ (integrated_square ha hb)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (integrable_square a b)
  filter_upwards with v
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa [SharedMoments.mellinAbs,kernel,critical] using transform_le_unshifted v

end
end ChenSections.LowerSwitchedProofMellinMoments
