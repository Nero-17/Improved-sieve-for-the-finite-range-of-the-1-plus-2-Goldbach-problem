import ChenSections.MiddleRevisedPoissonZeroKernelGlue

namespace ChenSections.MiddleRevised

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

noncomputable section

/-- The nonnegative derivative of the decrease in the logarithmic width modifier. -/
def poissonWidthDefect (u y : ℝ) : ℝ := 1 / u - u / (u ^ 2 + y ^ 2)

private theorem poissonWidthDefect_nonneg {u : ℝ} (uPos : 0 < u) (y : ℝ) : 0 ≤ poissonWidthDefect u y := by
  unfold poissonWidthDefect
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ (by positivity) uPos).2
  nlinarith only [sq_nonneg y]

private theorem poissonDensity_nonneg {d : ℝ} (dPos : 0 < d) (y : ℝ) : 0 ≤ normalizedPoissonDensity d y := by
  unfold normalizedPoissonDensity
  positivity

private theorem log_one_add_tendsto_zero {g : ℝ → ℝ} (gLimit : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun u => log (1 + g u)) atTop (𝓝 0) := by
  have added : Tendsto (fun u => 1 + g u) atTop (𝓝 1) := by
    simpa only [add_zero] using gLimit.const_add 1
  simpa only [Function.comp_def, log_one] using (continuousAt_log one_ne_zero).tendsto.comp added

private theorem poissonWidthPrimitive_eq_neg {u : ℝ} (uPos : 0 < u) (y : ℝ) :
    log u - log (u ^ 2 + y ^ 2) / 2 = -poissonLogWidth u y := by
  have ratio : 1 + y ^ 2 / u ^ 2 = (u ^ 2 + y ^ 2) / u ^ 2 := by field_simp [uPos.ne']
  unfold poissonLogWidth
  rw [ratio, Real.log_div (by positivity) (sq_pos_of_pos uPos).ne', Real.log_pow]
  norm_num
  ring

/-- The logarithmic width modifier is the integral of a nonnegative width defect. -/
theorem poissonLogWidth_eq_widthIntegral {d : ℝ} (dPos : 0 < d) (y : ℝ) :
    IntegrableOn (fun u => poissonWidthDefect u y) (Ioi d) ∧
      (∫ u in Ioi d, poissonWidthDefect u y) = poissonLogWidth d y := by
  let primitive (u : ℝ) := log u - log (u ^ 2 + y ^ 2) / 2
  have derivative (u : ℝ) (hu : u ∈ Ici d) : HasDerivAt primitive (poissonWidthDefect u y) u := by
    have uPos : 0 < u := dPos.trans_le hu
    have square := ((hasDerivAt_id' u).pow 2).add_const (y ^ 2)
    have formula := (Real.hasDerivAt_log uPos.ne').fun_sub
      ((square.log (show u ^ 2 + y ^ 2 ≠ 0 by positivity)).div_const 2)
    convert formula using 1
    norm_num [poissonWidthDefect, Pi.pow_apply, div_eq_mul_inv]
    ring
  have inverseLimit : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ratioLimit : Tendsto (fun u : ℝ => y ^ 2 / u ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (inverseLimit.pow 2).const_mul (y ^ 2)
  have limit : Tendsto primitive atTop (𝓝 0) := by
    have logarithm := (log_one_add_tendsto_zero ratioLimit).const_mul (-(1 / 2) : ℝ)
    simp only [mul_zero] at logarithm
    apply logarithm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u uPos
    rw [show primitive u = -poissonLogWidth u y from poissonWidthPrimitive_eq_neg uPos y]
    unfold poissonLogWidth
    ring
  have nonneg (u : ℝ) (hu : u ∈ Ioi d) : 0 ≤ poissonWidthDefect u y := poissonWidthDefect_nonneg (dPos.trans hu) y
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' derivative nonneg limit, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' derivative nonneg limit, zero_sub,
    show primitive d = -poissonLogWidth d y from poissonWidthPrimitive_eq_neg dPos y, neg_neg]

private theorem poissonWidthOuter_integral {d : ℝ} (dPos : 0 < d) :
    IntegrableOn (fun u => 1 / u - 1 / (d + u)) (Ioi d) ∧
      (∫ u in Ioi d, 1 / u - 1 / (d + u)) = log 2 := by
  let primitive (u : ℝ) := log u - log (d + u)
  have derivative (u : ℝ) (hu : u ∈ Ici d) : HasDerivAt primitive (1 / u - 1 / (d + u)) u := by
    have uPos : 0 < u := dPos.trans_le hu
    have shifted := ((hasDerivAt_id' u).const_add d).log (add_pos dPos uPos).ne'
    simpa only [one_div, primitive] using (Real.hasDerivAt_log uPos.ne').fun_sub shifted
  have inverseLimit : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ratioLimit : Tendsto (fun u : ℝ => d / u) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using inverseLimit.const_mul d
  have limit : Tendsto primitive atTop (𝓝 0) := by
    have logarithm := (log_one_add_tendsto_zero ratioLimit).neg
    simp only [neg_zero] at logarithm
    apply logarithm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u uPos
    have ratio : 1 + d / u = (d + u) / u := by
      field_simp [uPos.ne']
      ring
    dsimp [primitive]
    rw [ratio, Real.log_div (add_pos dPos uPos).ne' uPos.ne']
    ring
  have nonneg (u : ℝ) (hu : u ∈ Ioi d) : 0 ≤ 1 / u - 1 / (d + u) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (dPos.trans hu) (by linarith))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' derivative nonneg limit, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' derivative nonneg limit, zero_sub]
  dsimp [primitive]
  rw [← two_mul, Real.log_mul (by norm_num) dPos.ne']
  ring

private theorem poissonWidthDefect_average {d u : ℝ} (dPos : 0 < d) (uPos : 0 < u) :
    Integrable (fun y => normalizedPoissonDensity d y * poissonWidthDefect u y) ∧
    (∫ y : ℝ, normalizedPoissonDensity d y * poissonWidthDefect u y) = 1 / u - 1 / (d + u) := by
  have convolution : (∫ y : ℝ, normalizedPoissonDensity d y * normalizedPoissonDensity u y) =
      normalizedPoissonDensity (d + u) 0 := by
    have raw := normalizedPoissonDensity_convolution dPos uPos 0
    simpa only [zero_sub, normalizedPoissonDensity, neg_sq] using raw
  have pairIntegrable : Integrable (fun y => normalizedPoissonDensity d y * normalizedPoissonDensity u y) := by
    apply Integrable.of_integral_ne_zero
    rw [convolution]
    unfold normalizedPoissonDensity
    positivity
  have factor (y : ℝ) : normalizedPoissonDensity d y * (u / (u ^ 2 + y ^ 2)) =
      π * (normalizedPoissonDensity d y * normalizedPoissonDensity u y) := by
    have squarePositive : 0 < y ^ 2 + u ^ 2 := by positivity
    rw [show u ^ 2 + y ^ 2 = y ^ 2 + u ^ 2 by ring]
    unfold normalizedPoissonDensity
    field_simp [pi_ne_zero, squarePositive.ne', (show 0 < y ^ 2 + d ^ 2 by positivity).ne']
  have secondIntegrable : Integrable (fun y => normalizedPoissonDensity d y * (u / (u ^ 2 + y ^ 2))) :=
    (pairIntegrable.const_mul π).congr (Eventually.of_forall fun y => (factor y).symm)
  have firstIntegrable := (normalizedPoissonDensity_integrable dPos).mul_const (1 / u)
  have split (y : ℝ) : normalizedPoissonDensity d y * poissonWidthDefect u y =
      normalizedPoissonDensity d y * (1 / u) - normalizedPoissonDensity d y * (u / (u ^ 2 + y ^ 2)) := by
    rw [poissonWidthDefect, mul_sub]
  refine ⟨(firstIntegrable.sub secondIntegrable).congr (Eventually.of_forall fun y => (split y).symm), ?_⟩
  have second : (∫ y : ℝ, normalizedPoissonDensity d y * (u / (u ^ 2 + y ^ 2))) = 1 / (d + u) := by
    simp_rw [factor]
    rw [integral_const_mul, convolution]
    unfold normalizedPoissonDensity
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    field_simp [pi_ne_zero, (add_pos dPos uPos).ne']
  simp_rw [split]
  rw [integral_sub firstIntegrable secondIntegrable, integral_mul_const, normalizedPoissonDensity_integral dPos,
    one_mul, second]

/-- The normalized Poisson average of `z_d` is exactly `log 2`. -/
theorem normalizedPoisson_logWidth_moment {d : ℝ} (dPos : 0 < d) :
    Integrable (fun y => normalizedPoissonDensity d y * poissonLogWidth d y) ∧
      (∫ y : ℝ, normalizedPoissonDensity d y * poissonLogWidth d y) = log 2 := by
  let kernel (y u : ℝ) := ENNReal.ofReal (normalizedPoissonDensity d y * poissonWidthDefect u y)
  have kernelMeasurable : Measurable (Function.uncurry kernel) := by
    unfold Function.uncurry kernel normalizedPoissonDensity poissonWidthDefect
    fun_prop
  have alongWidth (y : ℝ) : (∫⁻ u in Ioi d, kernel y u) =
      ENNReal.ofReal (normalizedPoissonDensity d y * poissonLogWidth d y) := by
    unfold kernel
    have width := poissonLogWidth_eq_widthIntegral dPos y
    have nonneg : 0 ≤ᵐ[volume.restrict (Ioi d)] fun u => normalizedPoissonDensity d y * poissonWidthDefect u y := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact mul_nonneg (poissonDensity_nonneg dPos y) (poissonWidthDefect_nonneg (dPos.trans hu) y)
    rw [← ofReal_integral_eq_lintegral_ofReal (width.1.const_mul (normalizedPoissonDensity d y)) nonneg,
      integral_const_mul, width.2]
  have alongHeight (u : ℝ) (hu : u ∈ Ioi d) : (∫⁻ y : ℝ, kernel y u) = ENNReal.ofReal (1 / u - 1 / (d + u)) := by
    unfold kernel
    have uPos := dPos.trans hu
    have height := poissonWidthDefect_average dPos uPos
    have nonneg (y : ℝ) : 0 ≤ normalizedPoissonDensity d y * poissonWidthDefect u y :=
      mul_nonneg (poissonDensity_nonneg dPos y) (poissonWidthDefect_nonneg uPos y)
    rw [← ofReal_integral_eq_lintegral_ofReal height.1 (Eventually.of_forall nonneg), height.2]
  have nonnegativeIntegral : (∫⁻ y : ℝ, ENNReal.ofReal (normalizedPoissonDensity d y * poissonLogWidth d y)) =
      ENNReal.ofReal (log 2) := by
    calc
      _ = ∫⁻ y : ℝ, ∫⁻ u in Ioi d, kernel y u := lintegral_congr (fun y => (alongWidth y).symm)
      _ = ∫⁻ u in Ioi d, ∫⁻ y : ℝ, kernel y u := lintegral_lintegral_swap kernelMeasurable.aemeasurable
      _ = ∫⁻ u in Ioi d, ENNReal.ofReal (1 / u - 1 / (d + u)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact alongHeight u hu
      _ = _ := by
        have outer := poissonWidthOuter_integral dPos
        have nonneg : 0 ≤ᵐ[volume.restrict (Ioi d)] fun u => 1 / u - 1 / (d + u) := by
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (dPos.trans hu) (by linarith))
        rw [← ofReal_integral_eq_lintegral_ofReal outer.1 nonneg, outer.2]
  have measurable : Measurable (fun y => normalizedPoissonDensity d y * poissonLogWidth d y) := by
    unfold normalizedPoissonDensity poissonLogWidth
    fun_prop
  have nonneg (y : ℝ) : 0 ≤ normalizedPoissonDensity d y * poissonLogWidth d y := by
    refine mul_nonneg (poissonDensity_nonneg dPos y) ?_
    unfold poissonLogWidth
    exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))))
  have integrable : Integrable (fun y => normalizedPoissonDensity d y * poissonLogWidth d y) :=
    ⟨measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall nonneg)).2
      (nonnegativeIntegral ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨integrable, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall nonneg) measurable.aestronglyMeasurable,
    nonnegativeIntegral, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- The uniform normalized Poisson mean of the height logarithm for the R009 denominators. -/
theorem normalizedPoisson_log_height_moment_le {d : ℝ} (dPos : 0 < d) (dUpper : d ≤ 5 / 2) :
    Integrable (fun y => normalizedPoissonDensity d y * log (4 + |y|)) ∧
      (∫ y : ℝ, normalizedPoissonDensity d y * log (4 + |y|)) ≤ log 9.44 := by
  have width := normalizedPoisson_logWidth_moment dPos
  have constant := (normalizedPoissonDensity_integrable dPos).mul_const (log 4.72)
  have majorant := constant.add width.1
  have measurable : Measurable (fun y => normalizedPoissonDensity d y * log (4 + |y|)) := by
    unfold normalizedPoissonDensity
    fun_prop
  have nonneg (y : ℝ) : 0 ≤ normalizedPoissonDensity d y * log (4 + |y|) :=
    mul_nonneg (poissonDensity_nonneg dPos y) (Real.log_nonneg (by linarith [abs_nonneg y]))
  have pointwise (y : ℝ) : normalizedPoissonDensity d y * log (4 + |y|) ≤
      normalizedPoissonDensity d y * log 4.72 + normalizedPoissonDensity d y * poissonLogWidth d y := by
    have logarithm := Real.log_le_log (by positivity : 0 < 4 + |y|) (poissonLogWidth_height_le dPos dUpper y)
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', log_exp] at logarithm
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left logarithm (poissonDensity_nonneg dPos y)
  have integrable : Integrable (fun y => normalizedPoissonDensity d y * log (4 + |y|)) := by
    refine majorant.mono' measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (nonneg y)]
    exact pointwise y
  refine ⟨integrable, ?_⟩
  calc
    _ ≤ ∫ y : ℝ, normalizedPoissonDensity d y * log 4.72 + normalizedPoissonDensity d y * poissonLogWidth d y :=
      integral_mono integrable majorant pointwise
    _ = _ := by
      rw [integral_add constant width.1, integral_mul_const, normalizedPoissonDensity_integral dPos, one_mul, width.2,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num

private theorem poissonMellinDensity_zero_eq_scaled {d : ℝ} (dPos : 0 < d) (y : ℝ) :
    poissonMellinDensity d 0 y = (1 / (2 * d)) * normalizedPoissonDensity d y := by
  simp only [poissonMellinDensity, zero_mul, exp_zero, normalizedPoissonDensity]
  field_simp [pi_ne_zero, dPos.ne', (show 0 < y ^ 2 + d ^ 2 by positivity).ne']

/-- The logarithmic moment for the combined, unmodified R009 Mellin density. -/
theorem r009_poisson_mellin_log_height_moment_le :
    Integrable (fun y => r009PoissonMellinDensity 0 y * log (4 + |y|)) ∧
      (∫ y : ℝ, r009PoissonMellinDensity 0 y * log (4 + |y|)) ≤ ((1 + 4 / sqrt 3) / 13) * log 9.44 := by
  have rootPos : 0 < sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have rootUpper : sqrt (3 : ℝ) ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have fiveHalvesPos : (0 : ℝ) < 5 / 2 := by norm_num
  have left := normalizedPoisson_log_height_moment_le rootPos rootUpper
  have right := normalizedPoisson_log_height_moment_le fiveHalvesPos le_rfl
  let leftWeight := (8 / 13) * (1 / (2 * sqrt (3 : ℝ)))
  let rightWeight := (5 / 13) * (1 / (2 * (5 / 2 : ℝ)))
  have split (y : ℝ) : r009PoissonMellinDensity 0 y * log (4 + |y|) =
      leftWeight * (normalizedPoissonDensity (sqrt 3) y * log (4 + |y|)) +
        rightWeight * (normalizedPoissonDensity (5 / 2) y * log (4 + |y|)) := by
    unfold r009PoissonMellinDensity leftWeight rightWeight
    rw [poissonMellinDensity_zero_eq_scaled rootPos, poissonMellinDensity_zero_eq_scaled fiveHalvesPos]
    ring
  refine ⟨((left.1.const_mul leftWeight).add (right.1.const_mul rightWeight)).congr
    (Eventually.of_forall fun y => (split y).symm), ?_⟩
  simp_rw [split]
  rw [integral_add (left.1.const_mul leftWeight) (right.1.const_mul rightWeight), integral_const_mul, integral_const_mul]
  calc
    _ ≤ leftWeight * log 9.44 + rightWeight * log 9.44 :=
      add_le_add (mul_le_mul_of_nonneg_left left.2 (by unfold leftWeight; positivity))
        (mul_le_mul_of_nonneg_left right.2 (by unfold rightWeight; positivity))
    _ = _ := by
      unfold leftWeight rightWeight
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

#print axioms poissonLogWidth_eq_widthIntegral
#print axioms normalizedPoisson_logWidth_moment
#print axioms normalizedPoisson_log_height_moment_le
#print axioms r009_poisson_mellin_log_height_moment_le

end

end ChenSections.MiddleRevised
