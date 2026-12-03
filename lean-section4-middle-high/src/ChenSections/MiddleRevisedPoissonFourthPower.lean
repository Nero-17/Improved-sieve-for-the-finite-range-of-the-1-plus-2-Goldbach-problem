import ChenSections.MiddleRevisedPoissonZeroKernelGlue

namespace ChenSections.MiddleRevised

open Filter MeasureTheory Real

noncomputable section

/-- The scalar exponential majorant used once for each of the four long factors. -/
theorem le_exp_div_exp_one_mul {k : ℝ} (kPos : 0 < k) (x : ℝ) :
    x ≤ exp (k * x) / (exp 1 * k) := by
  have exponential : k * x ≤ exp (k * x - 1) := by
    linarith only [Real.add_one_le_exp (k * x - 1)]
  rw [Real.exp_sub] at exponential
  calc
    _ ≤ (exp (k * x) / exp 1) / k :=
      (le_div_iff₀ kPos).2 (by simpa only [mul_comm x k] using exponential)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The factor left when three pointwise powers are absorbed into the Mellin weight. -/
def poissonFourthCubeFactor (k f q h : ℝ) : ℝ :=
  (q / (exp 1 * k)) ^ 3 * exp (3 * k * (h / q) + 3 * k * log f + 3 * k * log 4.72)

/-- The explicit coefficient for one fourth-moment factor in the R009 two-width bound. -/
def r009PoissonFourthPowerBound (k f q h Q₀ J : ℝ) : ℝ :=
  ((1 + 4 / sqrt 3) / 13) * q ^ 3 * J * (4.72 : ℝ) ^ (3 * k) *
      exp (k * (3 * h / q + Q₀ / J + (3 * k) / (1 - 3 * k))) * f ^ (4 * k) /
    ((exp 1 * k) ^ 4 * (1 - 3 * k))

private theorem poissonFourthCubeFactor_nonneg {k q : ℝ} (kPos : 0 < k) (qPos : 0 < q)
    (f h : ℝ) : 0 ≤ poissonFourthCubeFactor k f q h := by
  unfold poissonFourthCubeFactor
  positivity

private theorem poisson_fourth_pointwise {d k f q h column : ℝ} (dPos : 0 < d) (dUpper : d ≤ 5 / 2)
    (kPos : 0 < k) (qPos : 0 < q) (y : ℝ) (columnNonneg : 0 ≤ column)
    (columnUpper : column ≤ h + q * (log f + log (4 + |y|))) :
    poissonMellinDensity d 0 y * column ^ 4 ≤
      poissonFourthCubeFactor k f q h * (poissonMellinDensity d (3 * k) y * column) := by
  have heightBound : log (4 + |y|) ≤ log (4.72 : ℝ) + poissonLogWidth d y := by
    have logarithm := Real.log_le_log (by positivity : 0 < 4 + |y|) (poissonLogWidth_height_le dPos dUpper y)
    rwa [Real.log_mul (by norm_num) (exp_pos _).ne', log_exp] at logarithm
  let exponent := h / q + log f + log 4.72 + poissonLogWidth d y
  have linearized : column ≤ q * exponent := by
    have cancel : q * (h / q) = h := by field_simp [qPos.ne']
    unfold exponent
    rw [mul_add, mul_add, mul_add, cancel]
    linarith only [columnUpper, mul_le_mul_of_nonneg_left heightBound qPos.le]
  have firstBound : column ≤ (q / (exp 1 * k)) * exp (k * exponent) := by
    calc
      _ ≤ q * exponent := linearized
      _ ≤ q * (exp (k * exponent) / (exp 1 * k)) :=
        mul_le_mul_of_nonneg_left (le_exp_div_exp_one_mul kPos exponent) qPos.le
      _ = _ := by ring
  have cubicBound : column ^ 3 ≤ poissonFourthCubeFactor k f q h * exp ((3 * k) * poissonLogWidth d y) := by
    calc
      _ ≤ ((q / (exp 1 * k)) * exp (k * exponent)) ^ 3 :=
        pow_le_pow_left₀ columnNonneg firstBound 3
      _ = _ := by
        rw [mul_pow, ← exp_nat_mul,
          show (3 : ℕ) * (k * exponent) =
            (3 * k * (h / q) + 3 * k * log f + 3 * k * log 4.72) + (3 * k) * poissonLogWidth d y by
              unfold exponent
              ring, exp_add]
        unfold poissonFourthCubeFactor
        ring
  have densityEq : poissonMellinDensity d (3 * k) y =
      poissonMellinDensity d 0 y * exp ((3 * k) * poissonLogWidth d y) := by
    simp only [poissonMellinDensity, zero_mul, exp_zero]
    ring
  calc
    _ = (poissonMellinDensity d 0 y * column) * column ^ 3 := by ring
    _ ≤ (poissonMellinDensity d 0 y * column) *
        (poissonFourthCubeFactor k f q h * exp ((3 * k) * poissonLogWidth d y)) :=
      mul_le_mul_of_nonneg_left cubicBound (mul_nonneg (poissonMellinDensity_nonneg dPos 0 y) columnNonneg)
    _ = _ := by rw [densityEq]; ring

/-- Three pointwise powers of the real column are bounded by one change of the two Mellin weights. -/
theorem r009_poisson_fourth_pointwise {k f q h column : ℝ} (kPos : 0 < k) (qPos : 0 < q) (y : ℝ)
    (columnNonneg : 0 ≤ column) (columnUpper : column ≤ h + q * (log f + log (4 + |y|))) :
    r009PoissonMellinDensity 0 y * column ^ 4 ≤
      poissonFourthCubeFactor k f q h * (r009PoissonMellinDensity (3 * k) y * column) := by
  have rootPos : 0 < sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have rootUpper : sqrt (3 : ℝ) ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have left := mul_le_mul_of_nonneg_left (poisson_fourth_pointwise rootPos rootUpper kPos qPos y
    columnNonneg columnUpper) (by norm_num : (0 : ℝ) ≤ 8 / 13)
  have right := mul_le_mul_of_nonneg_left (poisson_fourth_pointwise (by norm_num : (0 : ℝ) < 5 / 2)
    le_rfl kPos qPos y columnNonneg columnUpper) (by norm_num : (0 : ℝ) ≤ 5 / 13)
  unfold r009PoissonMellinDensity
  linarith only [left, right]

private theorem r009_poisson_fourth_close {k f q h Q₀ J : ℝ}
    (kPos : 0 < k) (threeKLtOne : 3 * k < 1) (fPos : 0 < f) (qPos : 0 < q) (J_pos : 0 < J) :
    poissonFourthCubeFactor k f q h * (((1 + 4 / sqrt 3) / 13) *
        ((Q₀ + J * log f) / (1 - 3 * k) + (3 * k) * J / (1 - 3 * k) ^ 2)) ≤
      r009PoissonFourthPowerBound k f q h Q₀ J := by
  let affine := Q₀ / J + log f + (3 * k) / (1 - 3 * k)
  let scale := poissonFourthCubeFactor k f q h * (((1 + 4 / sqrt 3) / 13) * (J / (1 - 3 * k)))
  have remainingPos : 0 < 1 - 3 * k := sub_pos.mpr threeKLtOne
  have cubeNonneg := poissonFourthCubeFactor_nonneg kPos qPos f h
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

/-- The column charge is affine in the logarithm of the conductor. -/
theorem poissonEnvelopeCharge_with_conductor {E : ℝ → ℝ} (E_integrable : Integrable E)
    (E_base_charge_integrable : Integrable (fun x => E x * (0.2 + log (4 + |x|)))) (ell C : ℝ) :
    Integrable (fun x => E x * (ell + 0.2 + log (4 + |x|))) ∧
      poissonEnvelopeCharge E ell C = poissonEnvelopeCharge E 0 C + poissonEnvelopeMass E * ell := by
  have split (x : ℝ) : E x * (ell + 0.2 + log (4 + |x|)) =
      E x * (0.2 + log (4 + |x|)) + ell * E x := by ring
  have conductorTerm := E_integrable.const_mul ell
  constructor
  · exact (E_base_charge_integrable.add conductorTerm).congr (Eventually.of_forall fun x => (split x).symm)
  · unfold poissonEnvelopeCharge poissonEnvelopeMass
    simp only [zero_add]
    simp_rw [split]
    rw [integral_add E_base_charge_integrable conductorTerm, integral_const_mul]
    ring

/-- The exact first-range fourth-moment charge for a nonnegative real column over primitive zeros. -/
theorem r009_dirichlet_poisson_fourth_integral_le [GeneralizedRiemannHypothesis] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {k q h C Q₀ : ℝ} (kPos : 0 < k) (threeKLtOne : 3 * k < 1) (qPos : 0 < q)
    {E : ℝ → ℝ} (E_measurable : Measurable E) (E_nonneg : ∀ x, 0 ≤ E x)
    (E_integrable : Integrable E) (E_base_charge_integrable : Integrable (fun x => E x * (0.2 + log (4 + |x|))))
    (C_nonneg : 0 ≤ C) (J_pos : 0 < poissonEnvelopeMass E)
    (chargeUpper : poissonEnvelopeCharge E 0 C ≤ Q₀)
    {column : ℝ → ℝ} (columnMeasurable : Measurable column) (columnNonneg : ∀ y, 0 ≤ column y)
    (columnLinear : ∀ y, column y ≤ h + q * (log f + log (4 + |y|)))
    (columnUpper : ∀ y, ENNReal.ofReal (column y) ≤ ENNReal.ofReal C + dirichletZeroEnvelope conductor primitive E y) :
    Integrable (fun y => r009PoissonMellinDensity 0 y * column y ^ 4) ∧
      (∫ y : ℝ, r009PoissonMellinDensity 0 y * column y ^ 4) ≤
        r009PoissonFourthPowerBound k f q h Q₀ (poissonEnvelopeMass E) := by
  have fPos : 0 < (f : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt conductor)
  have charge := poissonEnvelopeCharge_with_conductor E_integrable E_base_charge_integrable (log f) C
  have conductorChargeUpper : poissonEnvelopeCharge E (log f) C ≤ Q₀ + poissonEnvelopeMass E * log f := by
    rw [charge.2]
    exact add_le_add chargeUpper le_rfl
  have linearized := r009_dirichlet_poisson_mellin_integral_le χ conductor primitive
    (show 0 ≤ 3 * k by positivity) threeKLtOne E_measurable E_nonneg E_integrable charge.1
    le_rfl C_nonneg conductorChargeUpper columnMeasurable columnNonneg columnUpper
  have cubeNonneg := poissonFourthCubeFactor_nonneg kPos qPos (f : ℝ) h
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
    _ ≤ _ := (mul_le_mul_of_nonneg_left linearized.2 cubeNonneg).trans
      (r009_poisson_fourth_close kPos threeKLtOne fPos qPos J_pos)

theorem r009_poisson_first_k_valid {l : ℝ} (lengthLower : 27 / 4 < l) :
    0 < 9 / (4 * l) ∧ 3 * (9 / (4 * l)) < 1 := by
  have lPos : 0 < l := by linarith
  constructor
  · positivity
  · rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    linarith

#print axioms le_exp_div_exp_one_mul
#print axioms r009_poisson_fourth_pointwise
#print axioms poissonEnvelopeCharge_with_conductor
#print axioms r009_dirichlet_poisson_fourth_integral_le
#print axioms r009_poisson_first_k_valid

end

end ChenSections.MiddleRevised
