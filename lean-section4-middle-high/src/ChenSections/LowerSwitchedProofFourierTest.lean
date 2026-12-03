import ChenSections.LowerSwitchedProofFourierMass
import ChenSections.LowerSwitchedProofFourierEnvelope
import Zeta23.Defs

/-! The modulated trapezoidal window used in the Dirichlet explicit formula. -/

namespace ChenSections.LowerSwitchedProofFourierTest
open LowerSwitchedProofFourier LowerSwitchedProofFourierShape LowerSwitchedProofFourierPieces
open LowerSwitchedProofFourierEnvelope LowerSwitchedProofFourierMass LowerSwitchedProofLongNumerics
open Set Complex MeasureTheory Zeta23
noncomputable section

def test (l τ u : ℝ) : ℂ := (weight l u:ℂ)*phase (-τ) u

theorem test_continuous (l τ : ℝ) : Continuous (test l τ) :=
  (continuous_ofReal.comp (weight_continuous l)).mul (by unfold phase; fun_prop)

theorem test_compact (l τ : ℝ) : HasCompactSupport (test l τ) := by
  apply HasCompactSupport.intro (K := Icc 15.0875 (plateauEnd l+1)) isCompact_Icc
  intro u hu
  have hz : weight l u = 0 := by by_contra h; exact hu (weight_support l h)
  simp [test,hz]

theorem test_norm (l τ u : ℝ) : ‖test l τ u‖ = weight l u := by
  simp [test,phase_norm,abs_of_nonneg (weight_bounds l u).1]

theorem paperFT_shift (l τ t : ℝ) : paperFT (test l τ) (t:ℂ) = transform l (t-τ) := by
  unfold paperFT transform test phase
  congr 1
  funext u
  rw [mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem unshifted_quadratic {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (v : ℝ) :
    ‖transform l v‖*(1+v^2) ≤ massCap l+risingDecay+fallingDecay l+plateauDecay := by
  have h := transform_mass hB v
  have hp : 0 < plateauEnd l := by linarith
  have hd : 0 ≤ risingDecay+fallingDecay l+plateauDecay := by unfold risingDecay fallingDecay plateauDecay; positivity
  by_cases hz : v=0
  · subst v; simp only [zero_pow (by decide : 2≠0),add_zero,mul_one]; linarith
  have hm := (le_div_iff₀ (abs_pos.mpr hz)).mp (frequency_bound hB hz)
  have hsum := add_le_add (add_le_add (min_le_right risingMass (risingDecay/|v|))
    (min_le_right (fallingMass l) (fallingDecay l/|v|))) (min_le_right (plateauMass l) (plateauDecay/|v|))
  have hs := mul_le_mul_of_nonneg_right (hm.trans hsum) (abs_nonneg v)
  have he : (risingDecay/|v|+fallingDecay l/|v|+plateauDecay/|v|)*|v| = risingDecay+fallingDecay l+plateauDecay := by
    field_simp [abs_ne_zero.mpr hz]
  rw [he,mul_assoc,←sq,sq_abs] at hs
  linarith only [hs,h]

theorem modulated_decay {l : ℝ} (hB : 243/16 ≤ plateauEnd l) (τ : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖paperFT (test l τ) (t:ℂ)‖ ≤ C/(1+t^2) := by
  refine ⟨(massCap l+risingDecay+fallingDecay l+plateauDecay)*(2+2*τ^2),?_⟩
  intro t
  rw [paperFT_shift]
  apply (le_div_iff₀ (by positivity)).mpr
  have h := unshifted_quadratic hB (t-τ)
  have hh : 1+t^2 ≤ (1+(t-τ)^2)*(2+2*τ^2) := by
    nlinarith only [sq_nonneg (t-2*τ),mul_nonneg (sq_nonneg (t-τ)) (sq_nonneg τ)]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end
end ChenSections.LowerSwitchedProofFourierTest
