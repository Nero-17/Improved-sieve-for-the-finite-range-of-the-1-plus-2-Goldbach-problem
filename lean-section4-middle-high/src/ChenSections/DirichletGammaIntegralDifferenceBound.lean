import ChenSections.DirichletGammaIntegralDifference

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23 Filter

theorem gamma_difference_bound {x h b : ℝ} (hx : 0<x) (hh : 0<h) (hlog : 1≤Real.log x)
    (hb : 1/4≤b) (hb' : b<1) :
    ‖gammaIntegral (difference x h) b‖ ≤ 8+Real.log (x+h) := by
  have hx1 : 1≤x := by
    rw [← Real.exp_log hx]
    exact Real.one_le_exp (by linarith)
  have hb0 : 0<b := by linarith
  obtain ⟨C,hC⟩ := difference_decay hx hh
  have hs := gammaSeries (difference_continuous x h) (difference_integrable hx hh) hC hb0 hb'
  rw [difference_zero hx1 hh,mul_one] at hs
  have hsbound : ‖gammaIntegral (difference x h) b + (Real.eulerMascheroniConstant:ℂ) +
      laplacePair (difference x h) b‖ ≤ 3 := by
    apply le_of_tendsto' (hs.tendsto_sum_nat.norm)
    intro N
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ n ∈ Finset.range N, (3/2:ℝ)/((n:ℝ)+1)^2 := by
        apply Finset.sum_le_sum
        intro n _
        simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
          difference_tail_bound hx hh hlog hb hb'.le (m:=(n:ℝ)+1) (by positivity)
      _ = (3/2:ℝ)*∑ n ∈ Finset.range N, 1/((n:ℝ)+1)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ 3 := by nlinarith [inverse_square_partial_sum N,show 0≤2/((N:ℝ)+1) by positivity]
  have hγ : ‖(Real.eulerMascheroniConstant:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have ht := norm_sub_le (gammaIntegral (difference x h) b +
      (Real.eulerMascheroniConstant:ℂ) + laplacePair (difference x h) b)
    ((Real.eulerMascheroniConstant:ℂ) + laplacePair (difference x h) b)
  rw [show gammaIntegral (difference x h) b + (Real.eulerMascheroniConstant:ℂ) +
    laplacePair (difference x h) b - ((Real.eulerMascheroniConstant:ℂ) + laplacePair (difference x h) b) =
      gammaIntegral (difference x h) b by ring] at ht
  linarith [norm_add_le (Real.eulerMascheroniConstant:ℂ) (laplacePair (difference x h) b),
    difference_zero_pair_bound hx hh hlog hb]

theorem gamma_conductor_difference_bound {x h b q : ℝ} (hx : 0<x) (hh : 0<h)
    (hlog : 1≤Real.log x) (hq : 1≤q) (hb : 1/4≤b) (hb' : b<1) :
    ‖gammaIntegral (difference x h) b + (Real.log (q/Real.pi):ℂ)‖ ≤
      10*(1+Real.log q + Real.log (x+h)) := by
  have hq0 : 0<q := by linarith
  have hlogq := Real.log_nonneg hq
  have hl := Real.log_le_log hx (show x≤x+h by linarith)
  have hp : |Real.log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four]
  have hlogc : ‖(Real.log (q/Real.pi):ℂ)‖ ≤ Real.log q + 3 := by
    rw [Complex.norm_real,Real.norm_eq_abs,Real.log_div hq0.ne' Real.pi_ne_zero]
    exact (abs_sub _ _).trans (by simpa [abs_of_nonneg hlogq] using add_le_add_left hp (Real.log q))
  exact (norm_add_le _ _).trans (by linarith [gamma_difference_bound hx hh hlog hb hb'])

theorem gamma_conductor_sqrt_difference_bound {x b q : ℝ} (hx : 0<x) (hlog : 1≤Real.log x)
    (hq : 1≤q) (hb : 1/4≤b) (hb' : b<1) :
    ‖gammaIntegral (difference x (Real.sqrt x)) b + (Real.log (q/Real.pi):ℂ)‖ ≤
      10*(1+Real.log q+Real.log (x+Real.sqrt x)) :=
  gamma_conductor_difference_bound hx (Real.sqrt_pos.mpr hx) hlog hq hb hb'

end
end ChenSections.DirichletGammaIntegral
