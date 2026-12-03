import ChenSections.Section4SpectralFormula

namespace ChenSections.Section4Spectrum.Window
open Complex LowerSwitchedProofFourier LowerSwitchedProofFourierPieces
noncomputable section

private theorem piece_envelope {a b t : ℝ} (ha : 0<a) (hab : a≤b) (ht : t ≠ 0) (z : ℝ) :
    ‖(z:ℂ)*inverseIntegral a b t‖ ≤ min (|z| *(1/a-1/b)) (|z| *(2/a^2)/|t|) := by
  obtain ⟨h₁,h₂⟩ := inverse_square_piece ha hab t
  change ‖inverseIntegral a b t‖ ≤ _ at h₁
  change |t| *‖inverseIntegral a b t‖ ≤ _ at h₂
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine le_min (mul_le_mul_of_nonneg_left h₁ (abs_nonneg z)) ((le_div_iff₀ (abs_pos.mpr ht)).mpr ?_)
  convert mul_le_mul_of_nonneg_left h₂ (abs_nonneg z) using 1 <;> ring

theorem sharp_pieces (W : Window) {v : ℝ} (hv : v ≠ 0) :
    ‖W.transform v‖ ≤
      (min (1/W.first) ((2/((W.first-W.left)*W.left))/|v|) +
       min (1/W.first-1/W.last) ((2/W.first^2)/|v|) +
       min (1/W.last) ((2*W.right/((W.right-W.last)*W.last^2))/|v|))/|v| := by
  have hA := W.positive.trans W.lower
  have hB := hA.trans_le W.plateau
  have ht := hB.trans W.upper
  have hu := sub_pos.mpr W.lower
  have hd := sub_pos.mpr W.upper
  have hr := piece_envelope W.positive W.lower.le hv (-W.left/(W.first-W.left))
  have hm := piece_envelope hA W.plateau hv 1
  have hf := piece_envelope hB W.upper.le hv (W.right/(W.right-W.last))
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr W.positive.le) hu.le)] at hr
  rw [abs_of_pos (div_pos ht hd)] at hf
  simp only [ofReal_one,one_mul,abs_one] at hm
  have hr₀ : -(-W.left/(W.first-W.left))*(1/W.left-1/W.first) = 1/W.first := by
    field_simp [hu.ne',W.positive.ne',hA.ne'] <;> ring
  have hr₁ : -(-W.left/(W.first-W.left))*(2/W.left^2) = 2/((W.first-W.left)*W.left) := by
    field_simp [hu.ne',W.positive.ne'] <;> ring
  have hf₀ : W.right/(W.right-W.last)*(1/W.last-1/W.right) = 1/W.last := by
    field_simp [hd.ne',hB.ne',ht.ne'] <;> ring
  have hf₁ : W.right/(W.right-W.last)*(2/W.last^2) = 2*W.right/((W.right-W.last)*W.last^2) := by
    field_simp [hd.ne',hB.ne'] <;> ring
  rw [hr₀,hr₁] at hr
  rw [hf₀,hf₁] at hf
  apply (le_div_iff₀ (abs_pos.mpr hv)).mpr
  have he := congrArg norm (W.three_pieces v)
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm] at he
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add hr hm) hf))

theorem first_decay (W : Window) {v : ℝ} (hv : v ≠ 0) :
    ‖W.transform v‖ ≤ (2/W.first)/|v| := by
  refine (W.sharp_pieces hv).trans (div_le_div_of_nonneg_right ?_ (abs_nonneg v))
  have h := add_le_add (add_le_add (min_le_left (1/W.first) ((2/((W.first-W.left)*W.left))/|v|))
      (min_le_left (1/W.first-1/W.last) ((2/W.first^2)/|v|)))
    (min_le_left (1/W.last) ((2*W.right/((W.right-W.last)*W.last^2))/|v|))
  exact h.trans_eq (by ring)

end
end ChenSections.Section4Spectrum.Window
