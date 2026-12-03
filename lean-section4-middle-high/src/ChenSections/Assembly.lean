import ChenSections.Manuscript
import ChenSections.LowerSwitch
import ChenSections.UpperPositivity
import ChenSections.SwitchedIntegral
import ChenSections.LowerArithmetic
import ChenSections.UpperSupport
import ChenSections.UpperDecay
import ChenSections.UpperErrors
import ChenSections.UpperQuadrature
import ChenSections.EulerGamma

namespace ChenSections
open Manuscript

/-- The upper bound for c(0.089,1/3) includes the passage from the actual
integral to its eight-term rational majorant. -/
theorem switched_integral_bound :
    (∫ u in (0.089 : ℝ)..(1/3), Real.log (2-3*u)/(u*(1-u))) < 0.56071 :=
  lt_of_le_of_lt (SwitchedIntegral.integral_le_eight_terms (by norm_num)
    (by norm_num) (le_refl (1/3 : ℝ))) UpperPositivity.switched_polynomial_bound

/-- The numerical budgets for the reduced integral expressions, uniformly
on the upper half-line, using the actual integrals and Euler's constant. -/
theorem upper_integral_budgets (L : ℝ) (hL : 4600 ≤ L) :
    11.2273 < UpperDecay.lowerMain (Real.exp Real.eulerMascheroniConstant)
      (∫ x in (0:ℝ)..(UpperQuadrature.height:ℝ), UpperQuadrature.integrand 0 x) ∧
    UpperDecay.ordinaryMain L (Real.exp Real.eulerMascheroniConstant)
      (∫ x in (0:ℝ)..(UpperQuadrature.height:ℝ), UpperQuadrature.integrand 1 x) < 9.0704 ∧
    UpperDecay.switchedMain L (Real.exp Real.eulerMascheroniConstant)
      (∫ u in (0.089:ℝ)..(1/3), Real.log (2-3*u)/(u*(1-u))) < 2.1090 :=
  UpperDecay.uniform_main_budget hL EulerGamma.exp_gamma_bounds.1.le EulerGamma.exp_gamma_bounds.2.le
    UpperQuadrature.log_integrals.1.le UpperQuadrature.log_integrals.2.le switched_integral_bound.le

/-- The endpoint arithmetic in the units X V_N(z); the five analytic
hypotheses and the sieve comparison are displayed separately. -/
theorem lower_bound_of_estimates (N : ℕ) (hN : 0 < N)
    (ordinary principal firstCharacter secondCharacter endpoint : ℝ)
    (hordinary : 0.19019 < ordinary)
    (hprincipal : principal ≤ 0.169081 * 1.028068)
    (hfirst : firstCharacter ≤ 0.00332) (hsecond : secondCharacter ≤ 0.00504)
    (hendpoint : endpoint ≤ 3.1 / 10^31)
    (hsieve : ordinary - principal - firstCharacter - secondCharacter - endpoint ≤
      lowerWeight N / (((N : ℝ)/6) * lowerProduct N)) :
    0.008 * ((N : ℝ)/6) * lowerProduct N < lowerWeight N := by
  have h := LowerSwitch.first_cell_margin hordinary hprincipal hfirst hsecond hendpoint hsieve
  have hs : 0 < ((N : ℝ)/6) * lowerProduct N := mul_pos (by positivity) (lowerProduct_pos N)
  simpa only [mul_assoc] using (lt_div_iff₀ hs).mp h

/-- The stronger half-line conclusion for the manuscript's exact count, in
the units U_N N/L². Positivity of the infinite singular series is proved. -/
theorem upper_bound_of_estimates (N : ℕ) (hL : 4600 ≤ Real.log N)
    (lower ordinary switched progression rectangle residual : ℝ)
    (hc : lower - ordinary - switched - progression - rectangle - residual ≤
      (countedPrimes N).card / (singularSeries N * N / (Real.log N)^2))
    (h₀ : 11.2273 < lower) (h₁ : ordinary ≤ 9.0704) (h₂ : switched ≤ 2.1090)
    (hp : progression ≤ 0.00583) (hr : rectangle ≤ 0.000007) (he : residual ≤ 0.0000003) :
    0.0420627 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card ∧
    0.0059 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card := by
  have hN : 0 < N := by
    by_contra! hn
    have : N = 0 := by omega
    simp [this] at hL
    linarith
  have hscale : 0 < singularSeries N * N / (Real.log N)^2 :=
    div_pos (mul_pos (singularSeries_pos N) (by exact_mod_cast hN))
      (sq_pos_of_pos (by linarith))
  have h := (lt_div_iff₀ hscale).mp (UpperPositivity.halfline_margin hc h₀ h₁ h₂ hp hr he)
  have h' := lt_trans (mul_lt_mul_of_pos_right (by norm_num : (0.0059 : ℝ) < 0.0420627) hscale) h
  constructor
  · simpa only [div_eq_mul_inv, mul_assoc] using h
  · simpa only [div_eq_mul_inv, mul_assoc] using h'

/-- The two quantitative estimates outstanding at the lower endpoint apply
to genuine, explicitly defined arithmetic sums. -/
theorem lower_proposition_of_prime_bounds
    (ordinary : ∀ N : ℕ, Even N → 42.83 ≤ Real.log N → Real.log N ≤ 43 →
      0.19019 * (((N : ℝ)/6) * lowerProduct N) < LowerArithmetic.ordinaryPrimeScore N)
    (switched : ∀ N : ℕ, Even N → 42.83 ≤ Real.log N → Real.log N ≤ 43 →
      LowerArithmetic.sharpSwitchedHalfCharge N ≤
        (0.169081 * 1.028068 + 0.00836 + 3.1/10^31) * (((N : ℝ)/6) * lowerProduct N)) :
    LowerProposition := by
  intro N he hlo hhi
  have h := LowerArithmetic.ordinary_sub_sharpSwitch_le_lowerWeight N he hhi
  have hscale : 0 ≤ ((N : ℝ)/6) * lowerProduct N :=
    mul_nonneg (by positivity) (lowerProduct_pos N).le
  have hb := mul_le_mul_of_nonneg_right
    (by norm_num : (0.008 : ℝ) ≤ 0.19019 - (0.169081 * 1.028068 + 0.00836 + 3.1/10^31)) hscale
  linarith only [ordinary N he hlo hhi, switched N he hlo hhi, h, hb]

/- Actual finite upper-range branches with strict cutoffs and a multiset
switch (cardinality of triples). -/
noncomputable def upperScale (N : ℕ) := singularSeries N * N / (Real.log N)^2
noncomputable def upperOrdinaryDifference (N : ℕ) : ℝ :=
  let z := (N : ℝ) ^ (0.089 : ℝ)
  let y := (N : ℝ) ^ (1/3 : ℝ)
  ((UpperSupport.ordinarySurvivors N z).card : ℝ) -
    (∑ q ∈ UpperSupport.mediumPrimes N z y,
      (↑((UpperSupport.ordinarySurvivors N z).filter (fun m => q ∣ m)).card : ℝ))/2
noncomputable def upperSwitchedHalfCharge (N : ℕ) : ℝ :=
  ((UpperSupport.siftedSwitchedTriples N ((N : ℝ)^(0.089 : ℝ)) ((N : ℝ)^(1/3 : ℝ))).card : ℝ)/2
noncomputable def upperResidual (N : ℕ) : ℝ :=
  2*N / (N : ℝ)^(0.089 : ℝ) + (N : ℝ)^(1/3 : ℝ) + 1

theorem upperResidual_lt (N : ℕ) (hL : 4600 ≤ Real.log N) :
    upperResidual N < 0.0000003 * upperScale N := by
  have hN : 0 < (N : ℝ) := by
    by_contra! hn
    have hz : (N : ℝ) = 0 := le_antisymm hn (by positivity)
    rw [hz, Real.log_zero] at hL
    linarith
  have hlog : 0 < Real.log N := by linarith
  have ha : Real.exp (-0.089*Real.log N) = ((N : ℝ) ^ (0.089 : ℝ))⁻¹ := by
    rw [show -0.089 * Real.log N = -(Real.log N * 0.089) by ring, Real.exp_neg,
      Real.rpow_def_of_pos hN]
  have hb : Real.exp (-(1-1/3)*Real.log N) = (N : ℝ) ^ (1/3 : ℝ) / N := by
    rw [show -(1-1/3)*Real.log N = Real.log N * (1/3) - Real.log N by ring,
      Real.rpow_def_of_pos hN, Real.exp_sub, Real.exp_log hN]
  have hc : Real.exp (-Real.log N) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  have herr := (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.74)).mp
    (UpperDecay.residual (Real.log N) hL)
  have hmajor := lt_trans herr (mul_lt_mul_of_pos_left (UpperErrors.singularSeries_gt N)
    (by norm_num : (0:ℝ) < 0.0000003))
  rw [mul_comm ((Real.log N)^2)] at hmajor
  have he := (lt_div_iff₀ (sq_pos_of_pos hlog)).mpr hmajor
  have htimes := mul_lt_mul_of_pos_left he hN
  rw [ha,hb,hc] at htimes
  unfold upperResidual upperScale
  convert htimes using 1 <;> field_simp

/-- The two analytic branch estimates are stated directly for the sieve of
the actual prime complements and the multiset of switched triples. -/
theorem upper_proposition_of_sieve_bounds
    (ordinary : ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
      (11.2273-9.0704-0.00583) * upperScale N < upperOrdinaryDifference N)
    (switched : ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
      upperSwitchedHalfCharge N ≤ (2.1090+0.000007) * upperScale N) : UpperProposition := by
  intro N he hL
  obtain ⟨hz,hy,hcube⟩ := UpperSupport.tail_cutoffs N hL
  have hc := UpperSupport.tail_chen N _ _ hz hy hcube.ge
  change upperOrdinaryDifference N - upperSwitchedHalfCharge N -
    2*N / (N : ℝ)^(0.089 : ℝ) - (N : ℝ)^(1/3 : ℝ) - 1 ≤
      ((countedPrimes N).card : ℝ) at hc
  have hr := upperResidual_lt N hL
  unfold upperResidual at hr
  have hs : 0 ≤ upperScale N := by
    unfold upperScale
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (by positivity)) (sq_nonneg _)
  have hnet : 0.0059 * upperScale N < (countedPrimes N).card := by
    linarith only [hs, ordinary N he hL, switched N he hL, hr, hc]
  simpa only [upperScale, div_eq_mul_inv, mul_assoc] using hnet

end ChenSections
