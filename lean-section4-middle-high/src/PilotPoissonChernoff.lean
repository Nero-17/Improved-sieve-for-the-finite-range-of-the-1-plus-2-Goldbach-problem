import ChenSections.MiddleRevisedPoissonFourthPower

namespace UnifiedSievePilot

open ChenSections.MiddleRevised Filter MeasureTheory Real

noncomputable section

private theorem pilotPoissonFourthClose {k f q h Q₀ J : ℝ}
    (kPos : 0 < k) (threeKLtOne : 3 * k < 1) (fPos : 0 < f) (qPos : 0 < q) (J_pos : 0 < J) :
    poissonFourthCubeFactor k f q h * (((1 + 4 / sqrt 3) / 13) *
        ((Q₀ + J * log f) / (1 - 3 * k) + (3 * k) * J / (1 - 3 * k) ^ 2)) ≤
      r009PoissonFourthPowerBound k f q h Q₀ J := by
  let affine := Q₀ / J + log f + (3 * k) / (1 - 3 * k)
  let scale := poissonFourthCubeFactor k f q h * (((1 + 4 / sqrt 3) / 13) * (J / (1 - 3 * k)))
  have remainingPos : 0 < 1 - 3 * k := sub_pos.mpr threeKLtOne
  have cubeNonneg : 0 ≤ poissonFourthCubeFactor k f q h := by unfold poissonFourthCubeFactor; positivity
  have scaleNonneg : 0 ≤ scale := by unfold scale; positivity
  have expanded :
      (3 * k * (h / q) + 3 * k * log f + 3 * k * log 4.72) + k * affine =
      k * (3 * h / q + Q₀ / J + (3 * k) / (1 - 3 * k)) + log f * (4 * k) + log 4.72 * (3 * k) := by
    unfold affine
    ring
  calc
    _ = scale * affine := by
      unfold scale affine
      field_simp [J_pos.ne', remainingPos.ne']
    _ ≤ scale * (exp (k * affine) / (exp 1 * k)) :=
      mul_le_mul_of_nonneg_left (le_exp_div_exp_one_mul kPos affine) scaleNonneg
    _ = ((1 + 4 / sqrt 3) / 13) * (q / (exp 1 * k)) ^ 3 * (J / (1 - 3 * k)) *
          ((exp (3 * k * (h / q) + 3 * k * log f + 3 * k * log 4.72) * exp (k * affine)) / (exp 1 * k)) := by
      unfold scale poissonFourthCubeFactor
      ring
    _ = _ := by
      rw [← exp_add, expanded, exp_add, exp_add,
        ← Real.rpow_def_of_pos fPos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4.72)]
      unfold r009PoissonFourthPowerBound
      simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
      ring

/-- The switched fourth-moment bound with independent upper caps on the base
envelope charge and mass. The mass cap enters at the affine Mellin step. -/
theorem pilotPoissonFourth_le [ChenSections.GeneralizedRiemannHypothesis] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {k q h C chargeCap massCap : ℝ} (kPos : 0 < k) (threeKLtOne : 3 * k < 1) (qPos : 0 < q)
    {E : ℝ → ℝ} (E_measurable : Measurable E) (E_nonneg : ∀ x, 0 ≤ E x)
    (E_integrable : Integrable E)
    (E_base_charge_integrable : Integrable (fun x => E x * (0.2 + log (4 + |x|))))
    (C_nonneg : 0 ≤ C) (massCapPos : 0 < massCap)
    (chargeUpper : poissonEnvelopeCharge E 0 C ≤ chargeCap)
    (massUpper : poissonEnvelopeMass E ≤ massCap)
    {column : ℝ → ℝ} (columnMeasurable : Measurable column) (columnNonneg : ∀ y, 0 ≤ column y)
    (columnLinear : ∀ y, column y ≤ h + q * (log f + log (4 + |y|)))
    (columnUpper : ∀ y, ENNReal.ofReal (column y) ≤ ENNReal.ofReal C +
      dirichletZeroEnvelope conductor primitive E y) :
    Integrable (fun y => r009PoissonMellinDensity 0 y * column y ^ 4) ∧
      (∫ y : ℝ, r009PoissonMellinDensity 0 y * column y ^ 4) ≤
        r009PoissonFourthPowerBound k f q h chargeCap massCap := by
  have fPos : 0 < (f : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt conductor)
  have fLogNonneg : 0 ≤ log (f : ℝ) := Real.log_nonneg (by exact_mod_cast conductor.le)
  have charge := poissonEnvelopeCharge_with_conductor E_integrable E_base_charge_integrable (log f) C
  have conductorChargeUpper : poissonEnvelopeCharge E (log f) C ≤ chargeCap + massCap * log f := by
    rw [charge.2]
    exact add_le_add chargeUpper (mul_le_mul_of_nonneg_right massUpper fLogNonneg)
  have linearized := r009_dirichlet_poisson_mellin_integral_le χ conductor primitive
    (show 0 ≤ 3 * k by positivity) threeKLtOne E_measurable E_nonneg E_integrable charge.1
    le_rfl C_nonneg conductorChargeUpper columnMeasurable columnNonneg columnUpper
  have remainingPos : 0 < 1 - 3 * k := sub_pos.mpr threeKLtOne
  have linearizedCapped :
      (∫ y : ℝ, r009PoissonMellinDensity (3 * k) y * column y) ≤
        ((1 + 4 / sqrt 3) / 13) *
          ((chargeCap + massCap * log f) / (1 - 3 * k) + (3 * k) * massCap / (1 - 3 * k) ^ 2) := by
    refine linearized.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left massUpper (by positivity)
  have cubeNonneg : 0 ≤ poissonFourthCubeFactor k f q h := by unfold poissonFourthCubeFactor; positivity
  have measurableFourth : Measurable (fun y => r009PoissonMellinDensity 0 y * column y ^ 4) := by
    unfold r009PoissonMellinDensity poissonMellinDensity poissonLogWidth
    fun_prop
  have nonnegativeFourth (y : ℝ) : 0 ≤ r009PoissonMellinDensity 0 y * column y ^ 4 :=
    mul_nonneg (r009PoissonMellinDensity_nonneg 0 y) (pow_nonneg (columnNonneg y) _)
  have pointwise (y : ℝ) : r009PoissonMellinDensity 0 y * column y ^ 4 ≤
      poissonFourthCubeFactor k f q h * (r009PoissonMellinDensity (3 * k) y * column y) :=
    r009_poisson_fourth_pointwise kPos qPos y (columnNonneg y) (columnLinear y)
  have majorant := linearized.1.const_mul (poissonFourthCubeFactor k f q h)
  have fourthIntegrable : Integrable (fun y => r009PoissonMellinDensity 0 y * column y ^ 4) := by
    refine majorant.mono' measurableFourth.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nonnegativeFourth y)]
    exact pointwise y
  refine ⟨fourthIntegrable, ?_⟩
  calc
    _ ≤ ∫ y : ℝ, poissonFourthCubeFactor k f q h * (r009PoissonMellinDensity (3 * k) y * column y) :=
      integral_mono fourthIntegrable majorant pointwise
    _ = poissonFourthCubeFactor k f q h * (∫ y : ℝ, r009PoissonMellinDensity (3 * k) y * column y) := by
      rw [integral_const_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left linearizedCapped cubeNonneg).trans
      (pilotPoissonFourthClose kPos threeKLtOne fPos qPos massCapPos)

#print axioms pilotPoissonFourth_le

end

end UnifiedSievePilot
