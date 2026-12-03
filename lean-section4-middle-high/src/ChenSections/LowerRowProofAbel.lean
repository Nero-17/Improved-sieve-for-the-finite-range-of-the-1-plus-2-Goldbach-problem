import ChenSections.LowerRowProofVariation
namespace ChenSections.LowerRowProof
open MeasureTheory Set intervalIntegral Real
open scoped BigOperators
noncomputable section

private theorem indicator_integrable {f : ℝ → ℝ} {u w : ℝ} (c : ℝ)
    (h : IntervalIntegrable f volume u w) :
    IntervalIntegrable (fun t => if c ≤ t then f t else 0) volume u w := by
  apply intervalIntegrable_iff.mpr
  exact h.def'.indicator measurableSet_Ici

private theorem abel_one {F f : ℝ → ℝ} {u w : ℝ} (huw : u ≤ w)
    (hF : ∀ t ∈ Icc u w, HasDerivAt F (f t) t)
    (hf : ContinuousOn f (Icc u w)) (c : ℝ) :
    (if u < c ∧ c ≤ w then F c else 0) =
      (if c ≤ w then F w else 0) - (if c ≤ u then F u else 0) -
      ∫ t in u..w, if c ≤ t then f t else 0 := by
  have integral (a b : ℝ) (hua : u ≤ a) (hab : a ≤ b) (hbw : b ≤ w) :
      (∫ t in a..b, f t) = F b-F a := by
    apply integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact hF t ⟨hua.trans ht.1,ht.2.trans hbw⟩
    · exact (hf.mono (Set.Icc_subset_Icc hua hbw)).intervalIntegrable_of_Icc hab
  by_cases hcu : c ≤ u
  · have hcw := hcu.trans huw
    simp only [not_lt_of_ge hcu, false_and, ↓reduceIte, hcw, hcu]
    have id : (∫ t in u..w, if c ≤ t then f t else 0) = ∫ t in u..w, f t := by
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le huw] at ht
      simp [hcu.trans ht.1]
    rw [id, integral u w le_rfl huw le_rfl]
    ring
  · have huc : u < c := lt_of_not_ge hcu
    by_cases hcw : c ≤ w
    · simp only [huc,hcw,hcu,true_and,↓reduceIte,sub_zero]
      have hiL := indicator_integrable c
        ((hf.mono (Set.Icc_subset_Icc le_rfl hcw)).intervalIntegrable_of_Icc huc.le)
      have hiR := indicator_integrable c
        ((hf.mono (Set.Icc_subset_Icc huc.le le_rfl)).intervalIntegrable_of_Icc hcw)
      rw [← integral_add_adjacent_intervals hiL hiR]
      have hz : (∫ t in u..c, if c ≤ t then f t else 0) = ∫ _t in u..c, (0:ℝ) := by
        apply integral_congr_uIoo
        intro t ht
        rw [Set.uIoo_of_le huc.le] at ht
        simp [not_le_of_gt ht.2]
      have hr : (∫ t in c..w, if c ≤ t then f t else 0) = ∫ t in c..w, f t := by
        apply integral_congr
        intro t ht
        rw [Set.uIcc_of_le hcw] at ht
        simp [ht.1]
      rw [hz,hr,integral c w huc.le hcw le_rfl]
      simp
    · simp only [huc,hcw,hcu,and_false,↓reduceIte,sub_zero]
      have hz : (∫ t in u..w, if c ≤ t then f t else 0) = ∫ _t in u..w, (0:ℝ) := by
        apply integral_congr
        intro t ht
        rw [Set.uIcc_of_le huw] at ht
        simp [show ¬c ≤ t from fun h => hcw (h.trans ht.2)]
      rw [hz]; simp

/-- Reciprocal prime mass up to a logarithmic cutoff, using a finite sieve
universe. For the manuscript take primes through exp T. -/
def primeMass (primes : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ primes, if log (p:ℝ) ≤ t then 1/(p:ℝ) else 0
def primeRowSum (primes : Finset ℕ) (r : Row) : ℝ :=
  ∑ p ∈ primes, if (r.u:ℝ) < log (p:ℝ) ∧ log (p:ℝ) ≤ r.w
    then weight r.j r.coeff (log p)/p else 0
def discrepancy (primes : Finset ℕ) (B t : ℝ) := primeMass primes t - log t - B

private theorem mass_integrable (primes : Finset ℕ) {f : ℝ → ℝ} {u w : ℝ}
    (hf : IntervalIntegrable f volume u w) :
    IntervalIntegrable (fun t => f t * primeMass primes t) volume u w := by
  have h (p : ℕ) : IntervalIntegrable (fun t => if log (p:ℝ) ≤ t then f t/p else 0) volume u w :=
    indicator_integrable _ (hf.div_const _)
  have hh := IntervalIntegrable.sum primes (fun p _ => h p)
  convert hh using 1
  funext t
  simp only [primeMass,Finset.mul_sum,Finset.sum_apply,mul_ite,mul_zero,div_eq_mul_inv,one_mul]

private theorem finite_abel (primes : Finset ℕ) (r : Row) (hu : 0 < (r.u:ℝ)) (huw : (r.u:ℝ) ≤ r.w) :
    primeRowSum primes r =
      weight r.j r.coeff r.w * primeMass primes r.w -
      weight r.j r.coeff r.u * primeMass primes r.u -
      ∫ t in (r.u:ℝ)..r.w, deriv (weight r.j r.coeff) t * primeMass primes t := by
  let F := weight r.j r.coeff
  have hd (t : ℝ) (ht : t ∈ Set.Icc (r.u:ℝ) r.w) : HasDerivAt F (deriv F t) t :=
    (weight_hasDerivAt r.j r.coeff (hu.trans_le ht.1)).differentiableAt.hasDerivAt
  have hf : ContinuousOn (deriv F) (Set.Icc (r.u:ℝ) r.w) := by
    have eqn : Set.EqOn (deriv F) (fun t => positiveSlope r.coeff t-negativeSlope r.coeff t)
        (Set.Icc (r.u:ℝ) r.w) := fun t ht => (weight_hasDerivAt _ _ (hu.trans_le ht.1)).deriv
    apply ContinuousOn.congr _ eqn
    unfold positiveSlope negativeSlope
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (sub_ne_zero.mpr (one_lt_exp_iff.mpr (hu.trans_le hx.1)).ne'))
  have h_one (p : ℕ) :
      (if (r.u:ℝ)<log (p:ℝ) ∧ log (p:ℝ)≤r.w then F (log p)/p else 0) =
      F r.w*(if log (p:ℝ)≤r.w then 1/(p:ℝ) else 0) -
      F r.u*(if log (p:ℝ)≤r.u then 1/(p:ℝ) else 0) -
      ∫ t in (r.u:ℝ)..r.w, deriv F t * (if log (p:ℝ)≤t then 1/(p:ℝ) else 0) := by
    have H := congrArg (fun x:ℝ => x/(p:ℝ)) (abel_one huw hd hf (log p))
    simp only [sub_div,ite_div,zero_div] at H
    simpa only [div_eq_mul_inv, ← intervalIntegral.integral_mul_const, ite_mul, mul_ite, one_mul, zero_mul, mul_zero] using H
  unfold primeRowSum primeMass
  change _ = F _ * _ - F _ * _ - ∫ t in _.._, deriv F t * _
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => h_one p
  · intro p _
    simp only [mul_ite,mul_zero,div_eq_mul_inv,one_mul]
    exact indicator_integrable _ ((hf.intervalIntegrable_of_Icc huw).mul_const _)

/-- Finite partial summation, with the reciprocal-prime discrepancy kept at both endpoints. -/
theorem primeRowSum_le (primes : Finset ℕ) (B : ℝ) (r : Row)
    (hu : 0 < (r.u:ℝ)) (hw : (r.u:ℝ) ≤ r.w)
    (hM : ∀ t ∈ Icc (r.u:ℝ) r.w, |discrepancy primes B t| ≤ rho t) :
    primeRowSum primes r ≤ (∫ t in (r.u:ℝ)..r.w, weight r.j r.coeff t/t) +
      (∫ t in (r.u:ℝ)..r.w, rho t * |deriv (weight r.j r.coeff) t|) +
      weight r.j r.coeff r.w * discrepancy primes B r.w -
      weight r.j r.coeff r.u * discrepancy primes B r.u := by
  let F := weight r.j r.coeff
  let f := deriv F
  let I := Icc (r.u:ℝ) (r.w:ℝ)
  have ht0 (t : ℝ) (ht : t ∈ I) : 0 < t := hu.trans_le ht.1
  have hF : ContinuousOn F I := weight_continuousOn _ _ hu
  have hf : ContinuousOn f I := by
    have eqn : Set.EqOn f (fun t => positiveSlope r.coeff t-negativeSlope r.coeff t) I :=
      fun t ht => (weight_hasDerivAt _ _ (ht0 t ht)).deriv
    apply ContinuousOn.congr _ eqn
    unfold positiveSlope negativeSlope
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (sub_ne_zero.mpr (one_lt_exp_iff.mpr (ht0 x hx)).ne'))
  have hlog : ContinuousOn (fun t : ℝ => log t + B) I :=
    (Real.continuousOn_log.mono (fun t ht => (ht0 t ht).ne')).add continuousOn_const
  have h₁ : IntervalIntegrable (fun t => f t*(log t+B)) volume (r.u:ℝ) r.w :=
    (hf.mul hlog).intervalIntegrable_of_Icc hw
  have h₂ : IntervalIntegrable (fun t => F t/t) volume (r.u:ℝ) r.w :=
    (hF.div continuousOn_id (fun t ht => (ht0 t ht).ne')).intervalIntegrable_of_Icc hw
  have h₃ := mass_integrable primes (hf.intervalIntegrable_of_Icc hw)
  have hρ : Continuous rho := by unfold rho; fun_prop
  have h₄ : IntervalIntegrable (fun t => rho t * |f t|) volume (r.u:ℝ) r.w :=
    (hρ.continuousOn.mul hf.abs).intervalIntegrable_of_Icc hw
  have prodRule : (∫ t in (r.u:ℝ)..r.w, f t*(log t+B) + F t/t) =
      F r.w*(log (r.w:ℝ)+B) - F r.u*(log (r.u:ℝ)+B) := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => F t * (log t+B)) _ (h₁.add h₂)
    intro t ht
    rw [uIcc_of_le hw] at ht
    have hd : HasDerivAt F (f t) t :=
      (weight_hasDerivAt _ _ (ht0 t ht)).differentiableAt.hasDerivAt
    convert hd.mul ((Real.hasDerivAt_log (ht0 t ht).ne').add_const B) using 1 <;> ring
  rw [intervalIntegral.integral_add h₁ h₂] at prodRule
  have hint : (∫ t in (r.u:ℝ)..r.w, f t*(log t+B)) ≤
      ∫ t in (r.u:ℝ)..r.w, f t*primeMass primes t + rho t * |f t| := by
    apply integral_mono_on hw h₁ (h₃.add h₄)
    intro t ht
    have h := mul_le_mul_of_nonneg_right (hM t ht) (abs_nonneg (f t))
    have hn := neg_abs_le (discrepancy primes B t * f t)
    rw [abs_mul] at hn
    unfold discrepancy at h hn
    linarith only [h,hn]
  rw [intervalIntegral.integral_add h₃ h₄] at hint
  rw [finite_abel primes r hu hw]
  unfold discrepancy
  change F _ * _ - F _ * _ - _ ≤ _ + _ + F _ * _ - F _ * _
  dsimp only [F,f] at *
  linarith only [prodRule,hint]

end
end ChenSections.LowerRowProof

