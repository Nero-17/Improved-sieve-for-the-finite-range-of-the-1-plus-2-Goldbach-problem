import ChenSections.UpperDecay
import ChenSections.EulerGamma
import ChenSections.SwitchedIntegral
import ChenSections.UpperSieveIntegrals
import ChenSections.UpperMassProof

/-! The actual linear-sieve functions evaluated in the three main terms. -/
namespace ChenSections.UpperBranchMass
open Real UpperMassProof UpperSieveIntegrals
open UpperQuadrature (height integrand)

theorem sieve_profile {r : ℝ} (hr : r ∈ Set.Icc 1 (sieveParameter-1)) :
    r*upperFunction r = sieveConstant*upperProfile r :=
  profile_of_delay_equations _ _ (exp eulerMascheroniConstant)
    (fun _ hu => upper_initial hu) (fun _ hu => lower_delay hu.1)
    (fun _ hu => upper_delay hu.1) r hr

theorem function_integrals :
    sieveParameter*lowerFunction sieveParameter/(2*exp eulerMascheroniConstant) =
      log (sieveParameter-1) + (∫ x in (0:ℝ)..(height:ℝ), integrand 0 x) ∧
    sieveParameter/(2*exp eulerMascheroniConstant)*
      (∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) =
      log ((sieveParameter-1)*(1/3)/(0.4786-1/3)) +
        (∫ x in (0:ℝ)..(height:ℝ), integrand 1 x) :=
  sieve_integral_identities _ _ _ (exp_pos _) (fun _ h => sieve_profile h)
    (lower_delay (by norm_num [sieveParameter]))

/-- Equations (tail-m0), (tail-m1) and (tail-m2) in the original variables,
with the actual F, f, Euler constant and switched double-prime integral. -/
theorem main_budgets (L : ℝ) (hL : 4600 ≤ L) :
    11.2273 < (1-10^(-10:ℤ))/0.089*lowerFunction (0.4786/0.089) ∧
    (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ))) *
       ((∫ u in (0.089:ℝ)..(1/3:ℝ), upperFunction ((0.4786-u)/0.089)/u) +
          2*upperFunction ((0.4786-1/3)/0.089)/L^2) < 9.0704 ∧
    (1+10^(-10:ℤ))*upperFunction (0.474/(1/3))/(2*(1/3))*1.0001*(1+4/L) *
       ((∫ u in (0.089:ℝ)..(1/3:ℝ), log (2-3*u)/(u*(1-u))) + 2/L^2 +
         (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)) < 2.1090 := by
  have hswitch := lt_of_le_of_lt (SwitchedIntegral.integral_le_eight_terms (by norm_num)
    (by norm_num) (le_refl (1/3 : ℝ))) UpperPositivity.switched_polynomial_bound
  obtain ⟨h0,h1,h2⟩ := UpperDecay.uniform_main_budget hL EulerGamma.exp_gamma_bounds.1.le
    EulerGamma.exp_gamma_bounds.2.le UpperQuadrature.log_integrals.1.le
    UpperQuadrature.log_integrals.2.le hswitch.le
  obtain ⟨hI₀,hI₁⟩ := function_integrals
  have hF₁ := upper_initial (s := (0.4786-1/3)/0.089) (by constructor <;> norm_num)
  have hF₂ := upper_initial (s := 0.474/(1/3)) (by constructor <;> norm_num)
  unfold sieveConstant at hF₁ hF₂
  unfold sieveParameter at hI₀ hI₁
  have hE := exp_pos eulerMascheroniConstant
  have hL₀ : 0 < L := by linarith
  unfold UpperDecay.lowerMain at h0
  unfold UpperDecay.ordinaryMain at h1
  unfold UpperDecay.switchedMain at h2
  rw [←hI₀] at h0
  rw [←hI₁] at h1
  constructor
  · convert h0 using 1
    field_simp
  constructor
  · convert h1 using 1
    congr 1
    have e : 2*upperFunction ((0.4786-1/3)/0.089) =
        4*exp eulerMascheroniConstant*0.089/(0.4786-1/3) := by
      norm_num at hF₁ ⊢
      linarith only [hF₁]
    rw [e]
    field_simp
  · convert h2 using 1
    have e : upperFunction (0.474/(1/3))/(2*(1/3)) = exp eulerMascheroniConstant/0.474 :=
      by norm_num at hF₂ ⊢; linarith only [hF₂]
    rw [show (1+(10:ℝ)^(-10:ℤ))*upperFunction (0.474/(1/3))/(2*(1/3)) =
          (1+10^(-10:ℤ))*(upperFunction (0.474/(1/3))/(2*(1/3))) by ring, e]
    ring


private theorem primitive_cont {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt primitive x := by
  suffices h : HasDerivAt primitive (log (1+x)/(2+x)) x from h.continuousAt
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht' := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · exact (show Measurable (fun t : ℝ => log (1+t)/(2+t)) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  · fun_prop (disch := positivity)

private theorem log_kernel_bounds (x : ℝ) (hx : 0 ≤ x) (hH : x ≤ 1.38) :
    (2/3.38^2)*x ≤ log (1+x)/(2+x) ∧ log (1+x)/(2+x) ≤ 0.26 := by
  have hden : 0 < 2+x := by linarith
  let v := x/(2+x)
  have hv : 0 ≤ v := div_nonneg hx hden.le
  have hv' : v < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hl := sum_range_le_log_div hv hv' 1
  have hrat : (1+v)/(1-v) = 1+x := by dsimp [v]; field_simp; ring
  rw [hrat] at hl
  simp at hl
  have hLog : 2*x/(2+x) ≤ log (1+x) := by
    calc
      _ = 2*v := by unfold v; ring
      _ ≤ 2*(2⁻¹*log (1+x)) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ = _ := by ring
  have h₁ : 0 < 1+x := by linarith
  have hentry : log (2.25:ℝ) < 0.811 := by
    rw [show (2.25:ℝ) = (3/2)^2 by norm_num, log_pow, log_div (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,log_three_lt_d9]
  have ht := log_le_sub_one_of_pos (div_pos h₁ (by norm_num : (0:ℝ)<2.25))
  rw [log_div h₁.ne' (by norm_num)] at ht
  constructor
  · apply (le_div_iff₀ hden).mpr
    apply le_trans _ hLog
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show (2+x)^2 ≤ 3.38^2 by nlinarith) hx]
  · apply (div_le_iff₀ hden).mpr
    norm_num at ht hentry hH ⊢
    linarith only [ht,hentry,hH]

private theorem primitive_integrable {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => log (1+t)/(2+t)) MeasureTheory.volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  intro t ht
  have ht' : 0 ≤ t := hx.trans ht.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem primitive_lower {x : ℝ} (hx : 0 ≤ x) (hH : x ≤ 1.38) :
    x^2/3.38^2 ≤ primitive x := by
  have h := intervalIntegral.integral_mono_on hx
    (show IntervalIntegrable (fun t : ℝ => (2/3.38^2)*t) _ 0 x from
      (by fun_prop : Continuous _).intervalIntegrable _ _)
    (primitive_integrable le_rfl hx)
    (fun t ht => (log_kernel_bounds t ht.1 (ht.2.trans hH)).1)
  rw [intervalIntegral.integral_const_mul,integral_id] at h
  change _ ≤ ∫ t in (0:ℝ)..x, log (1+t)/(2+t)
  exact (by ring : x^2/3.38^2 = 2/3.38^2*((x^2-0^2)/2)) ▸ h

private theorem profile_ratio_anti {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1.38) :
    (1+primitive v)/(3+v) ≤ (1+primitive u)/(3+u) := by
  have hI := intervalIntegral.integral_mono_on h (primitive_integrable hu h) intervalIntegrable_const
    (fun t ht => (log_kernel_bounds t (hu.trans ht.1) (ht.2.trans hv)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI
  have hadd := intervalIntegral.integral_add_adjacent_intervals (primitive_integrable le_rfl hu)
    (primitive_integrable hu h)
  change primitive u + _ = primitive v at hadd
  have hStep : primitive v - primitive u ≤ 0.26*(v-u) := by linarith
  have hlarge : 0.26*(3+u) ≤ 1+primitive u := by
    have hlo := primitive_lower hu (h.trans hv)
    have hp := sq_nonneg (u-(0.26*3.38^2/2))
    norm_num at hlo hp ⊢
    nlinarith only [hlo,hp]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hStep (show 0 ≤ 3+u by linarith),
    mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr h)]

/-- Nonnegativity, continuity and monotonicity of the actual sieve weight
on exactly the portion needed for reciprocal-prime summation. -/
theorem upperFunction_nonneg {r : ℝ} (hr : r ∈ Set.Icc 1 (sieveParameter-1)) :
    0 ≤ upperFunction r := by
  have hH : max (r-3) 0 ≤ 1.38 := by unfold sieveParameter at hr; exact max_le (by linarith [hr.2]) (by norm_num)
  have hp := primitive_lower (le_max_right (r-3) 0) hH
  have hp' : 0 ≤ primitive (max (r-3) 0) := (div_nonneg (sq_nonneg _) (by norm_num)).trans hp
  have hP : 0 ≤ upperProfile r := by unfold upperProfile; linarith
  have hpos : 0 ≤ sieveConstant := by unfold sieveConstant; positivity
  have hmul := mul_nonneg hpos hP
  rw [←sieve_profile hr] at hmul
  exact nonneg_of_mul_nonneg_right hmul (by linarith [hr.1])

theorem upperFunction_anti : AntitoneOn upperFunction (Set.Icc 1 (sieveParameter-1)) := by
  intro r hr t ht hrt
  have hR := hr.1
  have hT := ht.1
  have hconst : 0 ≤ sieveConstant := by unfold sieveConstant; positivity
  have ratio (x : ℝ) (hx : x ∈ Set.Icc 1 (sieveParameter-1)) :
      upperFunction x = sieveConstant*(upperProfile x/x) := by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hc := sieve_profile hx
    field_simp; linarith
  rw [ratio r hr,ratio t ht]
  apply mul_le_mul_of_nonneg_left _ hconst
  have hcross (r t : ℝ) (h1 : 3 ≤ r) (h2 : r ≤ t) (h3 : t ≤ sieveParameter-1) :
      upperProfile t/t ≤ upperProfile r/r := by
    have h4 := profile_ratio_anti (u:=r-3) (v:=t-3) (by linarith) (by linarith)
      (by unfold sieveParameter at h3; linarith)
    simpa [upperProfile,max_eq_left (show 0 ≤ r-3 by linarith),
      max_eq_left (show 0 ≤ t-3 by linarith)] using h4
  by_cases h : 3 ≤ r
  · exact hcross _ _ h hrt ht.2
  · have hr' : upperProfile r = 1 := by simp [upperProfile, primitive, max_eq_right (by linarith : r-3 ≤ 0)]
    rw [hr']
    by_cases ht' : 3 ≤ t
    · calc
        _ ≤ upperProfile 3/3 := hcross _ _ le_rfl ht' ht.2
        _ ≤ 1/r := by simp [upperProfile,primitive]; gcongr; linarith
    · simp only [upperProfile,max_eq_right (by linarith : t-3 ≤ 0),primitive,intervalIntegral.integral_same,add_zero]
      gcongr

theorem upperFunction_cont : ContinuousOn upperFunction (Set.Icc 1 (sieveParameter-1)) := by
  have hp : Continuous upperProfile := by
    apply continuous_iff_continuousAt.2
    intro r
    exact continuousAt_const.add (ContinuousAt.comp (f := fun x : ℝ => max (x-3) 0) (x:=r)
      (primitive_cont (le_max_right (r-3) 0)) (by fun_prop))
  apply (show ContinuousOn (fun r:ℝ => sieveConstant*upperProfile r/r)
        (Set.Icc 1 (sieveParameter-1)) from
    ((continuousOn_const.mul hp.continuousOn).div continuousOn_id (fun x hx => by linarith [hx.1]))).congr
  intro x hx
  apply (eq_div_iff (by linarith [hx.1] : x≠0)).2
  linarith [sieve_profile hx]

end ChenSections.UpperBranchMass

