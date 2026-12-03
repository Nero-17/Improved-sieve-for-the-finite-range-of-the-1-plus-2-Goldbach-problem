import ChenSections.LowerSwitchedProofFourierPieces

/-! Sharp frequency-dependent estimates for the three derivative pieces of
the actual long-prime trapezoid. -/

namespace ChenSections.LowerSwitchedProofFourierEnvelope
open LowerSwitchedProofFourier LowerSwitchedProofFourierPieces LowerSwitchedProofLongNumerics
open Complex
noncomputable section

private theorem single {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : ℝ) (hv : v ≠ 0) (z : ℝ) :
    ‖(z:ℂ)*inverseIntegral a b v‖ ≤ min (|z| * (1/a-1/b)) (|z| * (2/a^2)/|v|) := by
  obtain ⟨h₁,h₂⟩ := inverse_square_piece ha hab v
  change ‖inverseIntegral a b v‖ ≤ _ at h₁
  change |v| * ‖inverseIntegral a b v‖ ≤ _ at h₂
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine le_min (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) ((le_div_iff₀ (abs_pos.mpr hv)).mpr ?_)
  convert mul_le_mul_of_nonneg_left h₂ (abs_nonneg z) using 1 <;> ring

theorem frequency_bound {l : ℝ} (hB : 243/16 ≤ plateauEnd l) {v : ℝ} (hv : v ≠ 0) :
    ‖transform l v‖ ≤
      (min risingMass (risingDecay/|v|)+min (fallingMass l) (fallingDecay l/|v|)+
       min (plateauMass l) (plateauDecay/|v|))/|v| := by
  have hB' : 0 < plateauEnd l := by linarith
  have hB1 : 0 < plateauEnd l+1 := by linarith
  have h₁ := single (a:=15.0875) (b:=243/16) (by norm_num) (by norm_num) v hv (-10*15.0875)
  have h₂ := single (a:=243/16) (b:=plateauEnd l) (by norm_num) hB v hv 1
  have h₃ := single hB' (show plateauEnd l ≤ plateauEnd l+1 by linarith) v hv (plateauEnd l+1)
  have hr : ‖(-10*15.0875:ℂ)*inverseIntegral 15.0875 (243/16) v‖ ≤ min risingMass (risingDecay/|v|) := by
    norm_num [risingMass,risingDecay] at h₁ ⊢
    exact h₁
  have hm : ‖inverseIntegral (243/16) (plateauEnd l) v‖ ≤ min (plateauMass l) (plateauDecay/|v|) := by
    simpa [plateauMass,risingMass,fallingMass,plateauDecay] using h₂
  have hf : ‖((plateauEnd l+1:ℝ):ℂ)*inverseIntegral (plateauEnd l) (plateauEnd l+1) v‖ ≤
      min (fallingMass l) (fallingDecay l/|v|) := by
    rw [abs_of_pos hB1] at h₃
    have he : (plateauEnd l+1)*(1/plateauEnd l-1/(plateauEnd l+1)) = fallingMass l := by
      unfold fallingMass
      field_simp [hB'.ne',hB1.ne'] <;> ring
    have hd : (plateauEnd l+1)*(2/(plateauEnd l)^2) = fallingDecay l := by unfold fallingDecay; ring
    rwa [he,hd] at h₃
  apply (le_div_iff₀ (abs_pos.mpr hv)).mpr
  have he := congrArg norm (three_pieces hB v)
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm] at he
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  linarith only [hr,hm,hf]

end
end ChenSections.LowerSwitchedProofFourierEnvelope
