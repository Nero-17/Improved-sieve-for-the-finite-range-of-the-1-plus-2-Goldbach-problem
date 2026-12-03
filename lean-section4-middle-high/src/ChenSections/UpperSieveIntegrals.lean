import ChenSections.UpperQuadrature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! Integral reduction for the [3,5] piece of the linear sieve in §3. -/
namespace ChenSections.UpperSieveIntegrals

open Real Set intervalIntegral MeasureTheory
open UpperQuadrature (height integrand)

noncomputable def primitive (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, log (1+t)/(2+t)

private theorem primitive_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt primitive (log (1+x)/(2+x)) x := by
  apply integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht' : 0 ≤ t := ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · exact (show Measurable (fun t : ℝ => log (1+t)/(2+t)) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  · fun_prop (disch := positivity)

/-- The identity reversing the order of integration in the two correction
integrals I₀ and I₁, established by a single integration by parts. -/
theorem delay_correction (j : ℝ) :
    (∫ x in (0:ℝ)..(height:ℝ), primitive x * (1/(3+x) + j/(1+(height:ℝ)-x))) =
      ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
  let v (x : ℝ) := log (3+x) - log (3+(height:ℝ)) - j*log (1+(height:ℝ)-x)
  have hh : 0 ≤ (height:ℝ) := by norm_num [height]
  have hv {x : ℝ} (hx : x ∈ uIcc 0 (height:ℝ)) :
      HasDerivAt v (1/(3+x) + j/(1+(height:ℝ)-x)) x := by
    rw [uIcc_of_le hh] at hx
    have h₁ := hx.1
    have h₂ := hx.2
    unfold v
    convert (((((hasDerivAt_id x).const_add 3).log (by dsimp; positivity)).sub_const _).sub
      (((((hasDerivAt_id x).const_sub (1+(height:ℝ))).log
         (by dsimp; linarith))).const_mul j)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hu {x : ℝ} (hx : x ∈ uIcc 0 (height:ℝ)) := primitive_deriv
    (x := x) ((uIcc_of_le hh ▸ hx : x ∈ Icc 0 (height:ℝ))).1
  have hi := integral_mul_deriv_eq_deriv_mul (u := primitive) (v := v)
    (a := 0) (b := (height:ℝ)) (fun _ hx => hu hx) (fun _ hx => hv hx)
  have hA : IntervalIntegrable (fun x : ℝ => log (1+x)/(2+x)) volume 0 (height:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    intro x hx
    have h₁ := hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hB : IntervalIntegrable (fun x : ℝ => 1/(3+x) + j/(1+(height:ℝ)-x)) volume 0 (height:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    intro x hx
    have h₁ := hx.1
    have h₂ := hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := linarith)
  specialize hi hA hB
  have hvH : v (height:ℝ) = 0 := by simp [v]
  have h0 : primitive 0 = 0 := by simp [primitive]
  rw [hvH, h0, mul_zero, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg] at hi
  refine hi.trans (intervalIntegral.integral_congr fun x hx => ?_)
  rw [uIcc_of_le hh] at hx
  have h₁ := hx.1
  unfold v integrand
  rw [log_div (by positivity) (by positivity)]
  ring


noncomputable def sieveParameter : ℝ := 0.4786/0.089

/-- The explicit [1,5] branch of rF(r)/(2 exp γ). -/
noncomputable def upperProfile (r : ℝ) : ℝ := 1 + primitive (max (r-3) 0)

private theorem profile_continuous : Continuous upperProfile := by
  apply continuous_iff_continuousAt.2
  intro r
  have hp := (primitive_deriv (le_max_right (r-3) 0)).continuousAt
  exact continuousAt_const.add (ContinuousAt.comp (f := fun x : ℝ => max (x-3) 0)
    (x := r) hp (by fun_prop))

private theorem weight_integrable (j l r : ℝ) (hl : 0 < l) (hlr : l ≤ r)
    (hr : r < sieveParameter) :
    IntervalIntegrable (fun x => (1/x + j/(sieveParameter-x))) volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hlr]
  intro x hx
  have h₁ := hx.1
  have h₂ := hx.2
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := linarith)

/-- The normalized delay integral from any starting point in [1,3].
Both sieve identities use this formula, with j equal to 0 or 1. -/
theorem integrated_profile (j b : ℝ) (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) :
    (∫ r in b..(sieveParameter-1), upperProfile r * (1/r + j/(sieveParameter-r))) =
      log ((sieveParameter-1)/b) + j*log (sieveParameter-b) +
        ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
  have hs : 4 < sieveParameter := by norm_num [sieveParameter]
  have hh : 0 ≤ (height:ℝ) := by norm_num [height]
  have hPH : 3 + (height:ℝ) = sieveParameter - 1 := by norm_num [height,sieveParameter]
  let w := fun r : ℝ => 1/r + j/(sieveParameter-r)
  have iw {l r : ℝ} (a : 0 < l) (b' : l ≤ r) (c : r < sieveParameter) :
      IntervalIntegrable w volume l r := weight_integrable j l r a b' c
  let extra := fun r : ℝ => (upperProfile r - 1)*w r
  have ix {l r : ℝ} (a : 0 < l) (b' : l ≤ r) (c : r < sieveParameter) :
      IntervalIntegrable extra volume l r :=
    (iw a b' c).continuousOn_mul (profile_continuous.sub continuous_const).continuousOn
  have hzero : (∫ r in b..3, extra r) = 0 := by
    calc
      _ = (∫ _ in b..(3:ℝ), (0:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb₃] at hx
        have hx₃ : x-3 ≤ 0 := by linarith [hx.2]
        simp [extra, upperProfile, max_eq_right hx₃, primitive]
      _ = _ := by simp
  have hrest : (∫ r in (3:ℝ)..(sieveParameter-1), extra r) =
        ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
    have hc := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := (height:ℝ)) extra 3
    rw [add_zero, hPH] at hc
    rw [←hc, ←delay_correction]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hh] at hx
    have ht : sieveParameter - (3+x) = 1+(height:ℝ)-x := by linarith
    simp [extra,upperProfile,w,ht,max_eq_left hx.1]
  have hext : (∫ r in b..(sieveParameter-1), extra r) =
        ∫ x in (0:ℝ)..(height:ℝ), integrand j x := by
    rw [←integral_add_adjacent_intervals (ix (by linarith) hb₃ (by linarith))
      (ix (by norm_num) (by linarith) (by linarith)), hzero, zero_add, hrest]
  have hbase : (∫ r in b..(sieveParameter-1), w r) =
      log ((sieveParameter-1)/b) + j*log (sieveParameter-b) := by
    have hI₁ : IntervalIntegrable (fun x : ℝ => 1/x) volume b (sieveParameter-1) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      intro x hx; have h₁ := hx.1; apply ContinuousAt.continuousWithinAt
      fun_prop (disch := linarith)
    have hI₂ : IntervalIntegrable (fun x : ℝ => 1/(sieveParameter-x)) volume b (sieveParameter-1) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      intro x hx; have h₂ := hx.2; apply ContinuousAt.continuousWithinAt
      fun_prop (disch := linarith)
    have hid : ∀ x : ℝ, w x = 1/x + j*(1/(sieveParameter-x)) := by intro x; dsimp [w]; ring
    simp_rw [hid]
    rw [intervalIntegral.integral_add hI₁ (hI₂.const_mul j), intervalIntegral.integral_const_mul,
      integral_one_div_of_pos (by linarith) (by linarith)]
    have hc := intervalIntegral.integral_comp_sub_left (a := b) (b := sieveParameter-1)
      (fun x : ℝ => 1/x) sieveParameter
    rw [show sieveParameter-(sieveParameter-1) = 1 by ring,
      integral_one_div_of_pos (by norm_num) (by linarith), div_one] at hc
    rw [hc]
  calc
    _ = ∫ r in b..(sieveParameter-1), w r + extra r := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [extra,w]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (iw (by linarith) (by linarith) (by linarith))
        (ix (by linarith) (by linarith) (by linarith)), hbase, hext]


/-- The affine substitution from the paper's u variable, including its
Jacobian and partial fractions. -/
theorem upper_profile_integral :
    sieveParameter * (∫ u in (0.089:ℝ)..(1/3:ℝ),
      upperProfile ((0.4786-u)/0.089) / ((0.4786-u)/0.089) / u) =
      log ((sieveParameter-1)*(1/3)/(0.4786-1/3)) +
        ∫ x in (0:ℝ)..(height:ℝ), integrand 1 x := by
  let b : ℝ := (0.4786-1/3)/0.089
  let h (r : ℝ) := upperProfile r * (1/r + 1/(sieveParameter-r))
  have transformed := intervalIntegral.integral_comp_mul_add (a := (0.089:ℝ)) (b := (1/3:ℝ)) h
    (c := -(1/0.089:ℝ)) (by norm_num) sieveParameter
  have he₁ : -(1/0.089:ℝ)*0.089+sieveParameter = sieveParameter-1 := by ring
  have he₂ : -(1/0.089:ℝ)*(1/3)+sieveParameter = b := by norm_num [sieveParameter,b]
  rw [he₁,he₂,smul_eq_mul,integral_symm (a:=b) (b:=sieveParameter-1)] at transformed
  have firstEq :
      sieveParameter * (∫ u in (0.089:ℝ)..(1/3:ℝ),
          upperProfile ((0.4786-u)/0.089) / ((0.4786-u)/0.089) / u) =
      (1/0.089:ℝ) * (∫ u in (0.089:ℝ)..(1/3:ℝ), h (-(1/0.089)*u+sieveParameter)) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have hl := hu.1
    have hh := hu.2
    have hdiff : 0 < 0.4786-u := by linarith
    have hr : 0 < (0.4786-u)/0.089 := div_pos hdiff (by norm_num)
    have he : -(1/0.089:ℝ)*u+sieveParameter = (0.4786-u)/0.089 := by unfold sieveParameter; ring
    have he' : sieveParameter-(0.4786-u)/0.089 = u/0.089 := by unfold sieveParameter; ring
    dsimp only
    unfold h
    rw [he,he']
    have hu' : 0 < u := by linarith
    unfold sieveParameter
    field_simp [ne_of_gt hr, ne_of_gt hu', ne_of_gt hdiff]
    ring
  rw [firstEq,transformed]
  have result := integrated_profile 1 b (by norm_num [b]) (by norm_num [b])
  rw [one_mul, ←log_mul (by norm_num [b,sieveParameter]) (by norm_num [b,sieveParameter])] at result
  have hlog : (sieveParameter-1)/b * (sieveParameter-b) =
      (sieveParameter-1)*(1/3)/(0.4786-1/3) := by norm_num [sieveParameter,b]
  rw [hlog] at result
  simpa only [h, ←mul_assoc, mul_neg, neg_mul, inv_neg, neg_neg,
    mul_inv_cancel₀ (by norm_num : (1/0.089:ℝ) ≠ 0), one_mul] using result

/-- Both identities from §3 for functions satisfying the [1,5] branch of
the upper sieve and the integrated delay equation for the lower sieve. -/
theorem sieve_integral_identities (F f : ℝ → ℝ) (eGamma : ℝ) (hE : 0 < eGamma)
    (hF : ∀ r ∈ Icc 1 (sieveParameter-1),
      r*F r = 2*eGamma*upperProfile r)
    (hf : sieveParameter*f sieveParameter =
      ∫ r in (1:ℝ)..(sieveParameter-1), F r) :
    sieveParameter*f sieveParameter/(2*eGamma) =
        log (sieveParameter-1) + (∫ x in (0:ℝ)..(height:ℝ), integrand 0 x) ∧
    sieveParameter/(2*eGamma)*(∫ u in (0.089:ℝ)..(1/3:ℝ), F ((0.4786-u)/0.089)/u) =
        log ((sieveParameter-1)*(1/3)/(0.4786-1/3)) +
          (∫ x in (0:ℝ)..(height:ℝ), integrand 1 x) := by
  have hs : 4 < sieveParameter := by norm_num [sieveParameter]
  constructor
  · rw [hf, div_eq_inv_mul, ←intervalIntegral.integral_const_mul]
    have h := integrated_profile 0 1 (by norm_num) (by norm_num)
    simp only [div_one, zero_mul, add_zero, zero_div] at h
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hr := hF x hx
    have hx' : x ≠ 0 := by linarith [hx.1]
    field_simp
    linarith
  · refine Eq.trans ?_ upper_profile_integral
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have hl := hu.1
    have hh := hu.2
    have ht : (0.4786-u)/0.089 ∈ Icc 1 (sieveParameter-1) := by
      constructor <;> norm_num [sieveParameter] <;> linarith
    have hr := hF _ ht
    have hrpos : (0.4786-u)/0.089 ≠ 0 := by linarith [ht.1]
    have hu' : u ≠ 0 := by linarith
    have hre : F ((0.4786-u)/0.089) = 2*eGamma*upperProfile ((0.4786-u)/0.089) /
        ((0.4786-u)/0.089) := (eq_div_iff hrpos).2 (by linarith)
    dsimp only
    rw [hre]
    field_simp


/-- Derivation of the [1,5] upper profile from the two integrated delay
equations and the standard initial value on [1,3]. Only the range actually
reached by the sieve parameters is required. -/
theorem profile_of_delay_equations (F f : ℝ → ℝ) (eGamma : ℝ)
    (initial : ∀ r ∈ Icc (1:ℝ) 3, r*F r = 2*eGamma)
    (lowerDelay : ∀ y ∈ Icc (2:ℝ) 4, y*f y = ∫ x in 1..(y-1), F x)
    (upperDelay : ∀ r ∈ Icc 3 (sieveParameter-1),
      r*F r = 2*eGamma + ∫ u in 2..(r-1), f u) :
    ∀ r ∈ Icc 1 (sieveParameter-1), r*F r = 2*eGamma*upperProfile r := by
  have hLow {y : ℝ} (hy : y ∈ Icc 2 4) :
      f y = 2*eGamma*log (y-1)/y := by
    have h₂ := hy.1
    have h₄ := hy.2
    apply (eq_div_iff (by linarith : y ≠ 0)).2
    rw [mul_comm, lowerDelay _ hy]
    calc
      _ = ∫ x in (1:ℝ)..(y-1), 2*eGamma*(1/x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        have hF := initial x ⟨hx.1, by linarith [hx.2]⟩
        dsimp only
        field_simp [show x ≠ 0 by linarith [hx.1]]
        linarith
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos
                            (by norm_num) (by linarith), div_one]
  intro r hr
  by_cases h : r ≤ 3
  · simpa [upperProfile, primitive, max_eq_right (show r-3 ≤ 0 by linarith)]
      using initial r ⟨hr.1,h⟩
  · have h₃ : 3 ≤ r := le_of_not_ge h
    have h₅ : r ≤ 5 := hr.2.trans (by norm_num [sieveParameter])
    rw [upperDelay _ ⟨h₃,hr.2⟩]
    have shift := integral_comp_add_left (a := (0:ℝ)) (b := r-3) f 2
    rw [add_zero,show 2+(r-3) = r-1 by ring] at shift
    rw [←shift]
    have hcorrect : (∫ x in (0:ℝ)..(r-3), f (2+x)) = 2*eGamma * primitive (r-3) := by
      unfold primitive
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      dsimp only
      rw [hLow (y := 2+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩,
          show 2+x-1=1+x by ring]
      ring
    rw [hcorrect]
    simp [upperProfile,max_eq_left (show 0 ≤ r-3 by linarith)]
    ring

end ChenSections.UpperSieveIntegrals

