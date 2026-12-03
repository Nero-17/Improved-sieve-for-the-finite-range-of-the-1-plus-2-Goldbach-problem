import ChenSections.MiddleRevisedLongRamp
import ChenSections.MiddleRevisedRadialEndpoint

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

noncomputable section

/-- The continuous density after averaging the two lower long-prime gates. -/
def upperSwitchGateAverage (total : ℝ) : ℝ :=
  (∫ first in (31 / 96 : ℝ)..(65 / 192 : ℝ),
    ∫ second in (31 / 96 : ℝ)..(65 / 192 : ℝ), longGateDensity total first second) /
      ((65 / 192 : ℝ) - 31 / 96) ^ 2

private theorem longGateDensity_nonnegative_of_positive_gates {total left right : ℝ}
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    0 ≤ longGateDensity total left right := by
  by_cases supported : left + right < total
  · rw [longGateDensity, ite_eq_left supported]
    have totalPositive : 0 < total := by linarith
    apply div_nonneg (Real.log_nonneg ?_) totalPositive.le
    apply (le_div_iff₀ (mul_pos leftPositive rightPositive)).mpr
    nlinarith only [mul_nonneg totalPositive.le (show 0 ≤ total - left - right by linarith)]
  · rw [longGateDensity, ite_eq_right supported]

theorem upperSwitchGateAverage_nonnegative (total : ℝ) :
    0 ≤ upperSwitchGateAverage total := by
  unfold upperSwitchGateAverage
  apply div_nonneg _ (sq_nonneg _)
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro left leftMem
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro right rightMem
  exact longGateDensity_nonnegative_of_positive_gates
    ((by norm_num : (0 : ℝ) < 31 / 96).trans_le leftMem.1)
    ((by norm_num : (0 : ℝ) < 31 / 96).trans_le rightMem.1)

theorem upperSwitchGateAverage_le_diagonals (total : ℝ) :
    upperSwitchGateAverage total ≤
      longGateDensity total (31 / 96) (31 / 96) / 4 +
      longGateDensity total (127 / 384) (127 / 384) / 2 +
      longGateDensity total (65 / 192) (65 / 192) / 4 := by
  by_cases positive : 0 < total
  · have midpoint : ((31 / 96 : ℝ) + 65 / 192) / 2 = 127 / 384 := by norm_num
    simpa only [upperSwitchGateAverage, midpoint] using
      (longGateDensity_pair_average_le_three_nodes
        (lower := (31 / 96 : ℝ)) (upper := (65 / 192 : ℝ)) positive (by norm_num) (by norm_num))
  · have nonpositive : total ≤ 0 := le_of_not_gt positive
    have off (left right : ℝ)
        (leftMem : left ∈ uIcc (31 / 96 : ℝ) (65 / 192 : ℝ))
        (rightMem : right ∈ uIcc (31 / 96 : ℝ) (65 / 192 : ℝ)) :
        longGateDensity total left right = 0 := by
      rw [uIcc_of_le (by norm_num : (31 / 96 : ℝ) ≤ 65 / 192)] at leftMem rightMem
      rw [longGateDensity, ite_eq_right (by linarith [leftMem.1, rightMem.1])]
    have averageZero : upperSwitchGateAverage total = 0 := by
      unfold upperSwitchGateAverage
      have zeroIntegral : (∫ first in (31 / 96 : ℝ)..(65 / 192 : ℝ),
          ∫ second in (31 / 96 : ℝ)..(65 / 192 : ℝ), longGateDensity total first second) =
          ∫ _ in (31 / 96 : ℝ)..(65 / 192 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro first firstMem
        calc
          _ = ∫ _ in (31 / 96 : ℝ)..(65 / 192 : ℝ), (0 : ℝ) :=
            intervalIntegral.integral_congr (fun second secondMem => off first second firstMem secondMem)
          _ = _ := by simp
      rw [zeroIntegral]
      simp
    rw [averageZero]
    have h₁ := longGateDensity_nonnegative_of_positive_gates
      (total := total) (left := 31 / 96) (right := 31 / 96) (by norm_num) (by norm_num)
    have h₂ := longGateDensity_nonnegative_of_positive_gates
      (total := total) (left := 127 / 384) (right := 127 / 384) (by norm_num) (by norm_num)
    have h₃ := longGateDensity_nonnegative_of_positive_gates
      (total := total) (left := 65 / 192) (right := 65 / 192) (by norm_num) (by norm_num)
    linarith only [h₁, h₂, h₃]

theorem upperSwitchGateAverage_measurable : Measurable upperSwitchGateAverage := by
  let gate := (volume : Measure ℝ).restrict (Ioc (31 / 96) (65 / 192))
  let : IsFiniteMeasure gate := isFiniteMeasure_restrict.mpr (by simp)
  let mixed (value : ℝ × ℝ × ℝ) := longGateDensity value.1 value.2.1 value.2.2
  have mixedMeasurable : Measurable mixed := by
    unfold mixed longGateDensity
    exact Measurable.ite
      (measurableSet_lt ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
        measurable_fst) (by fun_prop) measurable_const
  have inner : StronglyMeasurable (fun pair : ℝ × ℝ =>
      ∫ second, mixed (pair.1, pair.2, second) ∂gate) := by
    exact (mixedMeasurable.comp (by fun_prop : Measurable (fun value : (ℝ × ℝ) × ℝ =>
      (value.1.1, value.1.2, value.2)))).stronglyMeasurable.integral_prod_right'
  have outer : StronglyMeasurable (fun total : ℝ =>
      ∫ first, (∫ second, mixed (total, first, second) ∂gate) ∂gate) :=
    inner.integral_prod_right'
  unfold upperSwitchGateAverage
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (31 / 96 : ℝ) ≤ 65 / 192)]
  exact outer.measurable.div_const _

private theorem diagonalIntegral_eq_radial {total gate : ℝ} (gatePositive : 0 < gate) :
    (∫ u in Ioc (337 / 3600 : ℝ) total, longGateDensity (total - u) gate gate / u) / 4 =
      radialB total (337 / 3600) gate := by
  unfold radialB
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
  · exact Ioc_subset_Ioc_right (by linarith)
  · intro u hu
    have outside : ¬ u ≤ total - 2 * gate := fun upper => hu.2 ⟨hu.1.1, upper⟩
    rw [longGateDensity, ite_eq_right (by linarith [lt_of_not_ge outside]), zero_div]

/-- The short continuous column, before the quartic radial integration. -/
def upperSwitchWideRadialB (total : ℝ) : ℝ :=
  (∫ u in Ioc (337 / 3600 : ℝ) total, upperSwitchGateAverage (total - u) / u) / 4

/-- Averaging the actual wide gates before or after the short integration gives
the same three-node majorant. -/
theorem upperSwitchWideRadialB_le (total : ℝ) :
    upperSwitchWideRadialB total ≤ upperSwitchRadialB total := by
  let domain := Ioc (337 / 3600 : ℝ) total
  let profile (gate u : ℝ) := longGateDensity (total - u) gate gate / u
  let majorant (u : ℝ) :=
    profile (31 / 96) u / 4 + profile (127 / 384) u / 2 + profile (65 / 192) u / 4
  let actual (u : ℝ) := upperSwitchGateAverage (total - u) / u
  have integrableProfile (gate : ℝ) (gatePositive : 0 < gate) : IntegrableOn (profile gate) domain := by
    have numerator : Continuous (fun u : ℝ => longGateDensity (total - u) gate gate) :=
      (longGateDensity_continuous gatePositive gatePositive).comp (continuous_const.sub continuous_id)
    have continuous : ContinuousOn (profile gate) (Icc (337 / 3600 : ℝ) total) := by
      exact numerator.continuousOn.div continuous_id.continuousOn
        (fun u hu => ((by norm_num : (0 : ℝ) < 337 / 3600).trans_le hu.1).ne')
    rcases le_or_gt (337 / 3600 : ℝ) total with ordered | reversed
    · exact (continuous.intervalIntegrable_of_Icc ordered).1
    · simp [domain, Ioc_eq_empty_of_le reversed.le]
  have left := (integrableProfile (31 / 96) (by norm_num)).div_const 4
  have center := (integrableProfile (127 / 384) (by norm_num)).div_const 2
  have right := (integrableProfile (65 / 192) (by norm_num)).div_const 4
  have integrableMajorant : IntegrableOn majorant domain := (left.add center).add right
  have actualMeasurable : Measurable actual :=
    (upperSwitchGateAverage_measurable.comp (measurable_const.sub measurable_id)).div measurable_id
  have pointwise (u : ℝ) (hu : u ∈ domain) : actual u ≤ majorant u := by
    have positive : 0 < u := (by norm_num : (0 : ℝ) < 337 / 3600).trans hu.1
    have bound := div_le_div_of_nonneg_right (upperSwitchGateAverage_le_diagonals (total - u)) positive.le
    unfold actual majorant profile
    refine bound.trans_eq ?_
    ring
  have nonnegative (u : ℝ) (hu : u ∈ domain) : 0 ≤ actual u :=
    div_nonneg (upperSwitchGateAverage_nonnegative (total - u))
      ((by norm_num : (0 : ℝ) < 337 / 3600).trans hu.1).le
  have integrableActual : IntegrableOn actual domain :=
    integrableMajorant.mono' actualMeasurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (nonnegative u hu)]
        exact pointwise u hu)
  have compared := setIntegral_mono_on integrableActual integrableMajorant measurableSet_Ioc pointwise
  calc
    upperSwitchWideRadialB total ≤ (∫ u in domain, majorant u) / 4 :=
      div_le_div_of_nonneg_right compared (by norm_num)
    _ = upperSwitchRadialB total := by
      have sumIntegral : (∫ u in domain, majorant u) =
          (∫ u in domain, profile (31 / 96) u / 4 + profile (127 / 384) u / 2) +
            ∫ u in domain, profile (65 / 192) u / 4 := by
        simpa only [majorant, Pi.add_apply] using integral_add (left.add center) right
      have twoIntegral :
          (∫ u in domain, profile (31 / 96) u / 4 + profile (127 / 384) u / 2) =
          (∫ u in domain, profile (31 / 96) u / 4) + ∫ u in domain, profile (127 / 384) u / 2 :=
        integral_add left center
      have firstEq : (∫ u in domain, profile (31 / 96) u) / 4 =
          radialB total (337 / 3600) (31 / 96) := diagonalIntegral_eq_radial (by norm_num)
      have centerEq : (∫ u in domain, profile (127 / 384) u) / 4 =
          radialB total (337 / 3600) (127 / 384) := diagonalIntegral_eq_radial (by norm_num)
      have rightEq : (∫ u in domain, profile (65 / 192) u) / 4 =
          radialB total (337 / 3600) (65 / 192) := diagonalIntegral_eq_radial (by norm_num)
      rw [sumIntegral, twoIntegral, integral_div, integral_div, integral_div]
      unfold upperSwitchRadialB
      rw [← firstEq, ← centerEq, ← rightEq]
      ring

#print axioms upperSwitchWideRadialB_le

private theorem upperSwitchWideRadialB_measurable : Measurable upperSwitchWideRadialB := by
  let supported : Set (ℝ × ℝ) := {pair | (337 / 3600 : ℝ) < pair.2 ∧ pair.2 ≤ pair.1}
  let kernel (pair : ℝ × ℝ) := upperSwitchGateAverage (pair.1 - pair.2) / pair.2
  have supportMeasurable : MeasurableSet supported := by
    change MeasurableSet ({p : ℝ × ℝ | (337 / 3600 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have kernelMeasurable : Measurable kernel :=
    (upperSwitchGateAverage_measurable.comp (measurable_fst.sub measurable_snd)).div measurable_snd
  have slices : StronglyMeasurable (fun total : ℝ => ∫ u, supported.indicator kernel (total, u)) :=
    (kernelMeasurable.indicator supportMeasurable).stronglyMeasurable.integral_prod_right'
  have same : (fun total : ℝ => ∫ u, supported.indicator kernel (total, u)) =
      fun total => ∫ u in Ioc (337 / 3600 : ℝ) total, upperSwitchGateAverage (total - u) / u := by
    funext total
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => rfl
  unfold upperSwitchWideRadialB
  rw [same] at slices
  exact slices.measurable.div_const _

private theorem upperSwitchWideRadialB_nonnegative (total : ℝ) : 0 ≤ upperSwitchWideRadialB total := by
  unfold upperSwitchWideRadialB
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc :
    MeasurableSet (Ioc (337 / 3600 : ℝ) total))] with u hu
  exact div_nonneg (upperSwitchGateAverage_nonnegative (total - u))
    ((by norm_num : (0 : ℝ) < 337 / 3600).trans hu.1).le

/-- The continuous contribution of the actual two wide gates and short column. -/
theorem upperSwitchWideRadial_integral_bound {length : ℝ} (lengthLower : 90 ≤ length) :
    6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperSwitchWideRadialB (1 - v / length)) ≤
      0.276287 - 1.36325 / length := by
  let actual (v : ℝ) := quarticRadialDensity length v * upperSwitchWideRadialB (1 - v / length)
  let majorant (v : ℝ) := quarticRadialDensity length v * upperSwitchRadialB (1 - v / length)
  have majorantIntegrable : IntegrableOn majorant (Ioi (0 : ℝ)) :=
    upperSwitch_radialWeight_integrable lengthLower
  have densityMeasurable : Measurable (quarticRadialDensity length) := by
    unfold quarticRadialDensity
    fun_prop
  have actualMeasurable : Measurable actual :=
    densityMeasurable.mul (upperSwitchWideRadialB_measurable.comp (by fun_prop))
  have compared (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : actual v ≤ majorant v :=
    mul_le_mul_of_nonneg_left (upperSwitchWideRadialB_le _)
      (quarticRadialDensity_nonneg (by linarith) hv.le)
  have actualIntegrable : IntegrableOn actual (Ioi (0 : ℝ)) :=
    majorantIntegrable.mono' actualMeasurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => by
        have nonnegative : 0 ≤ actual v :=
          mul_nonneg (quarticRadialDensity_nonneg (by linarith) hv.le) (upperSwitchWideRadialB_nonnegative _)
        rw [Real.norm_eq_abs, abs_of_nonneg nonnegative]
        exact compared v hv)
  exact (mul_le_mul_of_nonneg_left
    (setIntegral_mono_on actualIntegrable majorantIntegrable measurableSet_Ioi compared) (by norm_num)).trans
      (upperSwitchRadial_integral_bound lengthLower)

#print axioms upperSwitchWideRadial_integral_bound

end

end ChenSections.MiddleRevised
