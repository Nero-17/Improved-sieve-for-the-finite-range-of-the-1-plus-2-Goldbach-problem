import ChenSections.LowerOrdinaryProofWindowSlope
import ChenSections.DirichletGammaIntegralMoments

namespace ChenSections.LowerOrdinaryProof
open DirichletLaplaceKernel MeasureTheory Set
noncomputable section

theorem absolute_laplace_moment {a : ℝ} (ha : 0<a) :
    (∫ u : ℝ, |u| *Real.exp (-(a*|u|))) = 2/a^2 := by
  have h := DirichletGammaIntegral.absolute_first_moment (m:=a/2) (by positivity)
  simpa only [show 2*(a/2)=a by ring, ← neg_mul,show 1/(2*(a/2)^2) = 2/a^2 by ring] using h

theorem difference_pair_tail {x b : ℝ} (hx : 1 ≤ x) (hb : 1/4 ≤ b) (n : ℕ) :
    ‖∫ u : ℝ, (leftWeight (3/2) x 0-leftWeight (3/2) x u)*evenWeight (2*(b+n+1)) u‖ ≤
      6*x/((n:ℝ)+1)^2 := by
  let a := 2*(b+n+1)-3/2
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have han : (n:ℝ)+1 ≤ a := by dsimp [a]; linarith
  have ha : 0<a := by linarith
  have hmass := absolute_laplace_moment ha
  have hint : Integrable (fun u : ℝ => |u| *Real.exp (-(a*|u|))) := by
    by_contra h; rw [integral_undef h] at hmass; exact (ne_of_lt (by positivity : 0<2/a^2)) hmass
  have hmajor (u : ℝ) :
      ‖(leftWeight (3/2) x 0-leftWeight (3/2) x u)*evenWeight (2*(b+n+1)) u‖ ≤
      (3*x)*(|u| *Real.exp (-(a*|u|))) := by
    rw [norm_mul,evenWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (window_change_le hx u)
      (Real.exp_pos (-(2*(b+n+1))*|u|)).le
    convert h using 1
    rw [mul_assoc (3*x*|u|),← Real.exp_add]
    dsimp [a]; ring_nf
  have h := norm_integral_le_of_norm_le (hint.const_mul (3*x)) (Filter.Eventually.of_forall hmajor)
  rw [integral_const_mul,hmass] at h
  exact h.trans (by
    rw [show 3*x*(2/a^2) = 6*x/a^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) han 2))

end
end ChenSections.LowerOrdinaryProof
