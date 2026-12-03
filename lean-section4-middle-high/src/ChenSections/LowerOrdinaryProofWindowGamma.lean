import ChenSections.LowerOrdinaryProofWindowMoments
import ChenSections.DirichletGammaIntegralRegularized
import ChenSections.DirichletGammaIntegralMoments

namespace ChenSections.LowerOrdinaryProof
open DirichletLaplaceKernel DirichletGammaIntegral Complex MeasureTheory Set
noncomputable section

theorem left_zero_norm {x : ℝ} (hx : 1 ≤ x) : ‖leftWeight (3/2) x 0‖ ≤ x := by
  rw [leftWeight,Complex.norm_real,Real.norm_eq_abs,mul_zero,Real.exp_zero,one_mul,
    max_eq_left (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr hx)]
  linarith

theorem quadratic_zero_pair {x b : ℝ} (hx : 1 ≤ x) (hb : 1/4 ≤ b) :
    ‖laplacePair (leftWeight (3/2) x) b‖ ≤ x^2 := by
  have hx0 : 0 < x := by linarith
  let major := (Iic (Real.log x)).indicator (fun u : ℝ => x*Real.exp u)
  have hint : Integrable major := by
    apply (integrable_indicator_iff measurableSet_Iic).2
    have h := (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1) (Real.log x)).const_mul x
    simpa only [IntegrableOn,one_mul] using h
  have hmass : (∫ u : ℝ, major u) = x^2 := by
    rw [show major = _ from rfl,integral_indicator measurableSet_Iic,integral_const_mul]
    have h := integral_exp_mul_Iic (by norm_num : (0:ℝ)<1) (Real.log x)
    simp [Real.exp_log hx0] at h
    rw [h]; ring
  rw [← hmass]
  apply norm_integral_le_of_norm_le hint
  apply ae_of_all
  intro u
  rw [norm_mul,leftWeight,evenWeight,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
  by_cases hu : u ≤ Real.log x
  · dsimp [major]; rw [indicator_of_mem (show u∈Iic (Real.log x) from hu)]
    have hm : max (x-Real.exp u) 0 ≤ x := max_le (sub_le_self _ (Real.exp_pos u).le) hx0.le
    have hrate : (3/2)*u+ -(2*b)*|u| ≤ u := by
      rcases le_total u 0 with h|h
      · rw [abs_of_nonpos h]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b by linarith) h]
      · rw [abs_of_nonneg h]
        nlinarith [mul_nonneg (show 0≤b-1/4 by linarith) h]
    calc
      _ ≤ (Real.exp ((3/2)*u)*x)*Real.exp (-(2*b)*|u|) := by gcongr
      _ = x*Real.exp ((3/2)*u+ -(2*b)*|u|) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hx0.le
  · have he := Real.exp_le_exp.mpr (le_of_not_ge hu)
    rw [Real.exp_log hx0] at he
    simp [major,hu,max_eq_right (sub_nonpos.mpr he)]

theorem quadratic_gamma_bound {x b : ℝ} (hx : 1≤x) (hb : 1/4≤b) (hb' : b<1) :
    ‖gammaIntegral (leftWeight (3/2) x) b‖ ≤ x^2+15*x := by
  have hxp : 0<x := by linarith
  have hbp : 0<b := by linarith
  let k := leftWeight (3/2) x
  have hi : Integrable k := leftWeight_integrable (by norm_num) hxp
  have hc : Continuous k := by unfold k leftWeight; fun_prop
  have hD := leftWeight_transform_bound (a:=3/2) (by norm_num) hxp
  have hs := gammaSeries hc hi hD hbp hb'
  have hk := left_zero_norm hx
  have htail (n : ℕ) :
      ‖k 0/((n:ℂ)+1) - laplacePair k ((n:ℝ)+1+b)‖ ≤ 7*x/((n:ℝ)+1)^2 := by
    let m : ℝ := (n:ℝ)+1
    have hm : 0<m := by dsimp [m]; positivity
    have h := laplacePair_regularization hi hm hbp
    have he : k 0/((n:ℂ)+1) - laplacePair k ((n:ℝ)+1+b) =
        k 0 * ((b/(m*(m+b)):ℝ):ℂ) + centeredPair k (m+b) := by simpa [m] using h
    rw [he]; apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hratio : b/(m*(m+b)) ≤ 1/m^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hb'.le),mul_nonneg hm.le hbp.le]
    have hpair := difference_pair_tail hx hb n
    change ‖centeredPair k (b+n+1)‖ ≤ _ at hpair
    rw [show b+(n:ℝ)+1 = m+b by dsimp [m]; ring] at hpair
    have hp := mul_le_mul hk hratio (by positivity) hxp.le
    change _ ≤ 7*x/m^2
    change ‖centeredPair k (m+b)‖ ≤ 6*x/m^2 at hpair
    calc
      _ ≤ x*(1/m^2)+6*x/m^2 := add_le_add hp hpair
      _ = _ := by ring
  have hsum : ‖gammaIntegral k b+(Real.eulerMascheroniConstant:ℂ)*k 0+laplacePair k b‖ ≤ 14*x := by
    apply le_of_tendsto' hs.tendsto_sum_nat.norm
    intro n
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (s:=Finset.range n) (fun j _ => htail j)).trans
    calc
      _ = (7*x)*(∑ j ∈ Finset.range n, 1/((j:ℝ)+1)^2) := by rw [Finset.mul_sum]; congr 1; ext; ring
      _ ≤ (7*x)*2 := mul_le_mul_of_nonneg_left ((inverse_square_partial_sum n).trans (sub_le_self _ (by positivity))) (by positivity)
      _ = _ := by ring
  have he : ‖(Real.eulerMascheroniConstant:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hγ : ‖(Real.eulerMascheroniConstant:ℂ)*k 0‖ ≤ x := by
    rw [norm_mul]; simpa using (mul_le_mul he hk (norm_nonneg _) zero_le_one)
  have htri := norm_sub_le (gammaIntegral k b+(Real.eulerMascheroniConstant:ℂ)*k 0+laplacePair k b)
    ((Real.eulerMascheroniConstant:ℂ)*k 0+laplacePair k b)
  rw [show gammaIntegral k b+(Real.eulerMascheroniConstant:ℂ)*k 0+laplacePair k b-
    ((Real.eulerMascheroniConstant:ℂ)*k 0+laplacePair k b) = gammaIntegral k b by ring] at htri
  change ‖gammaIntegral k b‖ ≤ _
  have hz : ‖laplacePair k b‖ ≤ x^2 := quadratic_zero_pair hx hb
  linarith [norm_add_le ((Real.eulerMascheroniConstant:ℂ)*k 0) (laplacePair k b)]

end
end ChenSections.LowerOrdinaryProof
