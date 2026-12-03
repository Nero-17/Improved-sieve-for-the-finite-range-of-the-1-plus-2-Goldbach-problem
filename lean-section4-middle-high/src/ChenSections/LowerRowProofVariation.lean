import ChenSections.LowerRowProof
namespace ChenSections.LowerRowProof
open Real intervalIntegral
noncomputable section

theorem positiveSlope_mono (a : Coefficients) (hC : 0 ≤ a.C) (hD : 0 ≤ a.D)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) : positiveSlope a u ≤ positiveSlope a t := by
  unfold positiveSlope
  gcongr

theorem negativeSlope_anti (a : Coefficients) (hA : 0 ≤ a.A)
    {u t : ℝ} (hu : 0 < u) (hut : u ≤ t) : negativeSlope a t ≤ negativeSlope a u := by
  have eqn (v : ℝ) (hv : 0 < v) :
      negativeSlope a v = a.A * (1/(exp v-1) + 1/(exp v-1)^2) := by
    have he : 0 < exp v-1 := by linarith [one_lt_exp_iff.mpr hv]
    unfold negativeSlope
    field_simp
    ring
  rw [eqn t (hu.trans_le hut), eqn u hu]
  have hu' : 0 < exp u-1 := by linarith [one_lt_exp_iff.mpr hu]
  have hh : exp u-1 ≤ exp t-1 := by gcongr
  apply mul_le_mul_of_nonneg_left _ hA
  exact add_le_add (one_div_le_one_div_of_le hu' hh)
    (one_div_le_one_div_of_le (sq_pos_of_pos hu') (pow_le_pow_left₀ hu'.le hh 2))

theorem rho_anti {u t : ℝ} (hu : 2 ≤ u) (hut : u ≤ t) : rho t ≤ rho u := by
  have hv := Real.add_one_le_exp ((t-u)/2)
  have hmul : t ≤ u*(1+(t-u)/2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hut)]
  have H := mul_le_mul_of_nonneg_right (hmul.trans (mul_le_mul_of_nonneg_left
    (show 1+(t-u)/2 ≤ exp ((t-u)/2) by linarith) (by linarith : 0 ≤ u))) (Real.exp_pos (-t/2)).le
  rw [mul_assoc, ←Real.exp_add, show (t-u)/2+-t/2 = -u/2 by ring] at H
  unfold rho
  linarith

private theorem positive_primitive (a : Coefficients) (t : ℝ) :
    HasDerivAt (fun x => (3/25) * variationPrimitive a x) (rho t * positiveSlope a t) t := by
  have hE := (Real.hasDerivAt_exp (t/2)).comp t ((hasDerivAt_id t).div_const 2)
  have hpoly := ((((hasDerivAt_id t).sub_const 2).const_mul (a.C+a.D)).add
    (((((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 4)).add_const 8)).const_mul a.D))
  have H := ((hE.const_mul 2).mul hpoly).const_mul (3/25)
  unfold variationPrimitive rho positiveSlope
  have eqexp : exp (-t/2) * exp t = exp (t/2) := by rw [← Real.exp_add]; congr 1; ring
  convert H using 1 <;> first | rfl |
    (simp only [Function.comp_apply, id_eq, Pi.add_apply, Pi.sub_apply, Nat.reduceSub,
      pow_one, Nat.cast_ofNat]; rw [← eqexp]; ring)

private theorem negative_primitive (a : Coefficients) (u : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun x => -(rho u*a.A/(exp x-1))) (rho u * negativeSlope a t) t := by
  have he : exp t-1 ≠ 0 := by linarith [one_lt_exp_iff.mpr ht]
  unfold negativeSlope
  convert ((hasDerivAt_const t (rho u*a.A)).div ((Real.hasDerivAt_exp t).sub_const 1) he).neg using 1 <;>
    first | rfl | ring

/-- The sign checks are taken only at the two endpoints, since the full
derivative is increasing. A row crossing zero pays for both variations. -/
theorem variation_le (j : ℕ) (a : Coefficients) (payPositive payNegative : Bool)
    {u w : ℝ} (hu : 2 ≤ u) (huw : u ≤ w) (hA : 0 ≤ a.A) (hC : 0 ≤ a.C) (hD : 0 ≤ a.D)
    (leftSign : payNegative = false → negativeSlope a u ≤ positiveSlope a u)
    (rightSign : payPositive = false → positiveSlope a w ≤ negativeSlope a w) :
    (∫ t in u..w, rho t * |deriv (weight j a) t|) ≤
      (if payPositive then positiveVariation a u w else 0) +
      (if payNegative then negativeVariation a u w else 0) := by
  have hu' : 0 < u := by linarith
  have nz : ∀ t ∈ Set.Icc u w, exp t-1 ≠ 0 := by
    intro t ht
    linarith [one_lt_exp_iff.mpr (hu'.trans_le ht.1)]
  have hpc : ContinuousOn (positiveSlope a) (Set.Icc u w) := by unfold positiveSlope; fun_prop
  have hnc : ContinuousOn (negativeSlope a) (Set.Icc u w) := by
    unfold negativeSlope
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (nz x hx))
  have hrc : Continuous rho := by unfold rho; fun_prop
  have hd : Set.EqOn (deriv (weight j a)) (fun t => positiveSlope a t - negativeSlope a t)
      (Set.Icc u w) := fun t ht => (weight_hasDerivAt j a (hu'.trans_le ht.1)).deriv
  have hc := (hpc.sub hnc).congr hd
  have hleft : IntervalIntegrable (fun t => rho t * |deriv (weight j a) t|) MeasureTheory.volume u w :=
    (hrc.continuousOn.mul hc.abs).intervalIntegrable_of_Icc huw
  let major (t : ℝ) := (if payPositive then rho t*positiveSlope a t else 0) +
    (if payNegative then rho u*negativeSlope a t else 0)
  have hmcont : ContinuousOn major (Set.Icc u w) := by
    unfold major
    cases payPositive <;> cases payNegative <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] <;> fun_prop
  have hm : IntervalIntegrable major MeasureTheory.volume u w := hmcont.intervalIntegrable_of_Icc huw
  let F (t : ℝ) := (if payPositive then (3/25)*variationPrimitive a t else 0) +
    (if payNegative then -(rho u*a.A/(exp t-1)) else 0)
  have hF (t : ℝ) (ht : t ∈ Set.uIcc u w) : HasDerivAt F (major t) t := by
    have ht' : 0 < t := hu'.trans_le ((Set.uIcc_of_le huw) ▸ ht).1
    dsimp [F, major]
    cases payPositive <;> cases payNegative <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    · exact hasDerivAt_const t 0
    · exact negative_primitive a u ht'
    · exact positive_primitive a t
    · exact (positive_primitive a t).add (negative_primitive a u ht')
  calc
    _ ≤ ∫ t in u..w, major t := by
      apply integral_mono_on huw hleft hm
      intro t ht
      rw [hd ht]
      have htp := hu'.trans_le ht.1
      have hP : 0 ≤ positiveSlope a t := by unfold positiveSlope; positivity
      have hN : 0 ≤ negativeSlope a t := by unfold negativeSlope; positivity
      have hR : 0 ≤ rho t := by unfold rho; positivity
      have hNegative := mul_le_mul_of_nonneg_right (rho_anti hu ht.1) hN
      have hSignP (hp : payNegative = false) : negativeSlope a t ≤ positiveSlope a t :=
        (negativeSlope_anti a hA hu' ht.1).trans ((leftSign hp).trans (positiveSlope_mono a hC hD hu'.le ht.1))
      have hSignN (hp : payPositive = false) : positiveSlope a t ≤ negativeSlope a t :=
        (positiveSlope_mono a hC hD htp.le ht.2).trans ((rightSign hp).trans (negativeSlope_anti a hA htp ht.2))
      unfold major
      cases payPositive <;> cases payNegative <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      · rw [sub_eq_zero.mpr (le_antisymm (hSignN rfl) (hSignP rfl)),abs_zero,mul_zero]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hSignN rfl))]
        nlinarith [mul_nonneg hR hP]
      · rw [abs_of_nonneg (sub_nonneg.mpr (hSignP rfl))]
        nlinarith [mul_nonneg hR hN]
      · calc
          _ ≤ rho t * (positiveSlope a t + negativeSlope a t) := by
            gcongr
            exact abs_le.mpr ⟨by linarith,by linarith⟩
          _ ≤ _ := by linarith
    _ = F w - F u := integral_eq_sub_of_hasDerivAt hF hm
    _ = _ := by
      unfold F positiveVariation negativeVariation
      cases payPositive <;> cases payNegative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
end
end ChenSections.LowerRowProof

