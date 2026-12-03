import ChenSections.Section4SpectralWindow

namespace ChenSections.Section4Spectrum.Window
open Complex MeasureTheory Set Zeta23 Zeta23.ThmE
open LowerSwitchedProofFourier LowerSwitchedProofFourierPieces
noncomputable section

/-- The two estimates for a single affine-in-reciprocal piece. -/
private theorem piece {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (z t : ℝ) :
    ‖(z:ℂ)*inverseIntegral a b t‖ ≤ |z| *(1/a-1/b) ∧
    |t| *‖(z:ℂ)*inverseIntegral a b t‖ ≤ |z| *(2/a^2) := by
  obtain ⟨hm,hd⟩ := inverse_square_piece ha hab t
  change ‖inverseIntegral a b t‖ ≤ _ at hm
  change |t| *‖inverseIntegral a b t‖ ≤ _ at hd
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨mul_le_mul_of_nonneg_left hm (abs_nonneg z), ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg z)

def decay (W : Window) : ℝ :=
  |-W.left/(W.first-W.left)| *(2/W.left^2)+2/W.first^2+
    |W.right/(W.right-W.last)| *(2/W.last^2)

theorem quadratic_bound (W : Window) (t : ℝ) : ‖W.transform t‖ * t^2 ≤ W.decay := by
  have hr := (piece W.positive W.lower.le (-W.left/(W.first-W.left)) t).2
  have hm := (piece (W.positive.trans W.lower) W.plateau 1 t).2
  simp only [ofReal_one,one_mul,abs_one] at hm
  have hf := (piece ((W.positive.trans W.lower).trans_le W.plateau) W.upper.le
    (W.right/(W.right-W.last)) t).2
  have he := congrArg norm (W.three_pieces t)
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have ht := he.le.trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  have h := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
  rw [mul_add,mul_add] at h
  have h' : |t| *(|t| *‖W.transform t‖) = ‖W.transform t‖*t^2 := by
    calc
      _ = ‖W.transform t‖*|t|^2 := by ring
      _ = _ := by rw [sq_abs]
  rw [h'] at h
  exact h.trans (add_le_add (add_le_add hr hm) hf)

theorem modulated_decay (W : Window) (τ : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖paperFT (W.test τ) (t:ℂ)‖ ≤ C/(1+t^2) := by
  let M : ℝ := ∫ u : ℝ, |W.weight u|
  have hm (v : ℝ) : ‖W.transform v‖ ≤ M := by
    unfold transform
    simpa only [M,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      using norm_integral_le_integral_norm (fun u : ℝ => (W.weight u:ℂ)*phase v u)
  refine ⟨(M+W.decay)*(2+2*τ^2),?_⟩
  intro t
  rw [W.transform_shift]
  apply (le_div_iff₀ (by positivity)).mpr
  have h : ‖W.transform (t-τ)‖*(1+(t-τ)^2) ≤ M+W.decay := by
    rw [mul_add,mul_one]
    exact add_le_add (hm _) (W.quadratic_bound _)
  have hh : 1+t^2 ≤ (1+(t-τ)^2)*(2+2*τ^2) := by
    nlinarith only [sq_nonneg (t-2*τ),mul_nonneg (sq_nonneg (t-τ)) (sq_nonneg τ)]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The actual multiplicity-weighted zero sum for the compact finite-range window. -/
theorem explicit_formula (W : Window) [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) (τ : ℝ) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ)*paperFT (W.test τ) (gammaOf ρ)) ∧
      ∑' ρ : Z.carrier, (Z.mult ρ : ℂ)*paperFT (W.test τ) (gammaOf ρ) =
        literatureRHSchi (parity χ) q (coeff χ) (W.test τ) :=
  DirichletWindowFormula.continuous_formula χ hq hprim (W.test τ)
    (W.continuous_test τ) (W.compact_test τ) (W.modulated_decay τ)

end
end ChenSections.Section4Spectrum.Window
