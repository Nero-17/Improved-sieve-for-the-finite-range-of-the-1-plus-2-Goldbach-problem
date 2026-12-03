import SprintTailLowMarkClassical
import SprintTailQuadratureCheck
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open MeasureTheory Polynomial Real

noncomputable section

/-- The directed calibrated classical baseline used by the actual tail. -/
theorem tailClassicalLowMarkNet_lower : 0.4065696748 ≤ tailClassicalLowMarkNet := by
  have logRoot := (Rat.cast_le.mpr
      (show 1.40282366 ≤ (ordinaryRationalLogStep 61 15 28).1 by decide +kernel)).trans
    (ordinaryRationalLogStep_sound (numerator := 61) (denominator := 15) (by decide) (by decide) 28).1
  have logMark := (ordinaryRationalLogStep_sound (numerator := 945) (denominator := 527)
      (by decide) (by decide) 20).2.trans (Rat.cast_le.mpr
      (show (ordinaryRationalLogStep 945 527 20).2 ≤ 0.58398438 by decide +kernel))
  have cubicCast : (((1744781 : ℚ) / 100000000 : ℚ) : ℝ) ≤
      ((tailQuadratureCubic.eval (16 / 15) : ℚ) : ℝ) := Rat.cast_le.mpr tailQuadratureCubic_rational
  have markedCast : ((tailQuadratureMarked.eval (16 / 15) : ℚ) : ℝ) ≤
      (((21709336 : ℚ) / 100000000 : ℚ) : ℝ) := Rat.cast_le.mpr tailQuadratureMarked_rational
  rw [← tailPolynomial_at_rational] at cubicCast markedCast
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at logRoot logMark cubicCast markedCast
  have cubic := cubicCast.trans (tailQuadratureCubic_lower (width := 16 / 15) (by norm_num) (by norm_num))
  have marked := tailQuadratureMarked_upper.trans (add_le_add_left markedCast _)
  have bracket :
      0.22827963 ≤
        2 * (log (61 / 15) + tailSieveCubicIntegral (16 / 15)) / (76 / 15) -
          tailSieveMarkedIntegral - (15 / 76) * log (945 / 527) := by
    norm_num [div_eq_mul_inv] at logRoot logMark cubic marked ⊢
    linarith only [logRoot, logMark, cubic, marked]
  rw [tailClassicalLowMarkNet_eq]
  calc
    _ ≤ 1.78107 * 0.22827963 := by norm_num
    _ ≤ _ := mul_le_mul ChenSections.EulerGamma.exp_gamma_bounds.1.le bracket
      (by norm_num) (exp_pos _).le

#print axioms tailClassicalLowMarkNet_lower

end

end UnifiedSievePilot
