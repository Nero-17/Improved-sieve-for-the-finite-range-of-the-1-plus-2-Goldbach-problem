import ChenSections.MiddleRevisedPoissonEnvelopeCore
import ChenSections.MiddleRevisedPoissonHeight
import ChenSections.MiddleRevisedPoissonKernelRepresentation
import Mathlib.MeasureTheory.Integral.Prod

namespace ChenSections.MiddleRevised

open Filter MeasureTheory Real Set Zeta23 Zeta23.ThmE DirichletWindowFormula
open scoped ENNReal

noncomputable section

/-- Translation and Tonelli for the convolution of a nonnegative kernel with a zero envelope. -/
theorem lintegral_mul_tsum_translate {ι : Type*} [Countable ι] (γ : ι → ℝ) (m : ι → ℝ≥0∞)
    {kernel envelope : ℝ → ℝ≥0∞} (kernelMeasurable : Measurable kernel)
    (envelopeMeasurable : Measurable envelope) :
    (∫⁻ y : ℝ, kernel y * (∑' i, m i * envelope (y - γ i))) =
      ∫⁻ x : ℝ, envelope x * (∑' i, m i * kernel (x + γ i)) := by
  have leftMeasurable (i : ι) : Measurable (fun y => kernel y * (m i * envelope (y - γ i))) := by
    fun_prop
  have rightMeasurable (i : ι) : Measurable (fun x => envelope x * (m i * kernel (x + γ i))) := by
    fun_prop
  calc
    _ = ∫⁻ y : ℝ, ∑' i, kernel y * (m i * envelope (y - γ i)) := by
      simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' i, ∫⁻ y : ℝ, kernel y * (m i * envelope (y - γ i)) :=
      lintegral_tsum (fun i => (leftMeasurable i).aemeasurable)
    _ = ∑' i, ∫⁻ x : ℝ, envelope x * (m i * kernel (x + γ i)) := by
      congr 1
      funext i
      rw [← lintegral_sub_right_eq_self (fun x => envelope x * (m i * kernel (x + γ i))) (γ i)]
      apply lintegral_congr
      intro y
      simp only [sub_add_cancel]
      ac_rfl
    _ = _ := by
      rw [← lintegral_tsum (fun i => (rightMeasurable i).aemeasurable)]
      simp_rw [ENNReal.tsum_mul_left]

/-- The normalized Poisson density viewed as a nonnegative integrand. -/
def poissonDensityENN (width y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (normalizedPoissonDensity width y)

private theorem poissonDensityENN_measurable (width : ℝ) : Measurable (poissonDensityENN width) := by
  unfold poissonDensityENN normalizedPoissonDensity
  fun_prop

private theorem normalizedPoissonDensity_nonneg {width : ℝ} (widthPos : 0 < width) (y : ℝ) :
    0 ≤ normalizedPoissonDensity width y := by
  unfold normalizedPoissonDensity
  positivity

theorem poissonDensityENN_lintegral {width : ℝ} (widthPos : 0 < width) :
    ∫⁻ y : ℝ, poissonDensityENN width y = 1 := by
  unfold poissonDensityENN
  rw [← ofReal_integral_eq_lintegral_ofReal (normalizedPoissonDensity_integrable widthPos)
    (Eventually.of_forall (normalizedPoissonDensity_nonneg widthPos)), normalizedPoissonDensity_integral widthPos]
  norm_num

private theorem zeroCarrier_countable (zeros : ZeroConfig) : zeros.carrier.Countable := by
  refine (Set.countable_iUnion (fun n : ℕ => (zeros.finite_window (-(n : ℝ)) n).countable)).mono ?_
  intro ρ hρ
  obtain ⟨n, hn⟩ := exists_nat_gt |ρ.im|
  exact Set.mem_iUnion.mpr ⟨n, hρ, by linarith [neg_abs_le ρ.im], (le_abs_self ρ.im).trans hn.le⟩

/-- The upper envelope over the actual primitive Dirichlet zeros with multiplicity. -/
def dirichletZeroEnvelope {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (conductor : 1 < q) (primitive : χ.IsPrimitive) (E : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  let zeros := LZeros (LSeam_of conductor primitive)
  ∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ≥0∞) * ENNReal.ofReal (E (y - ρ.val.im))

/-- A usual real pointwise bound by the zero sum also bounds the nonnegative column. -/
theorem ofReal_le_dirichlet_zeroColumn {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (conductor : 1 < q) (primitive : χ.IsPrimitive) {E : ℝ → ℝ} (E_nonneg : ∀ x, 0 ≤ E x)
    {C A y : ℝ} (C_nonneg : 0 ≤ C)
    (upper : let zeros := LZeros (LSeam_of conductor primitive)
      A ≤ C + ∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * E (y - ρ.val.im)) :
    ENNReal.ofReal A ≤ ENNReal.ofReal C + dirichletZeroEnvelope conductor primitive E y := by
  let zeros := LZeros (LSeam_of conductor primitive)
  let term (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) * E (y - ρ.val.im)
  change A ≤ C + ∑' ρ, term ρ at upper
  have termNonneg (ρ : zeros.carrier) : 0 ≤ term ρ := mul_nonneg (Nat.cast_nonneg _) (E_nonneg _)
  refine (ENNReal.ofReal_le_ofReal upper).trans ?_
  rw [ENNReal.ofReal_add C_nonneg (tsum_nonneg termNonneg)]
  refine add_le_add le_rfl ?_
  by_cases summable : Summable term
  · rw [ENNReal.ofReal_tsum_of_nonneg termNonneg summable]
    apply le_of_eq
    change (∑' ρ, ENNReal.ofReal (term ρ)) =
      ∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ≥0∞) * ENNReal.ofReal (E (y - ρ.val.im))
    congr 1
    funext ρ
    unfold term
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [tsum_eq_zero_of_not_summable summable, ENNReal.ofReal_zero]
    exact zero_le

private theorem dirichlet_poisson_spectral_upper [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {width base : ℝ} (baseLower : 5 / 4 ≤ base) (baseUpper : base ≤ 5 / 2) (ordered : base ≤ width)
    {ell : ℝ} (conductorUpper : Real.log q ≤ ell) (x : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ≥0∞) * poissonDensityENN width (x + ρ.val.im)) ≤
      ENNReal.ofReal ((ell + 0.2 + log (4 + |x|) + log (width / base)) / (2 * π)) := by
  let zeros := LZeros (LSeam_of conductor primitive)
  let term (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) * (width / (width ^ 2 + (ρ.val.im - (-x)) ^ 2))
  have bound := poisson_height_bound_scaled χ conductor primitive baseLower baseUpper ordered (-x)
  change Summable term ∧ 2 * (∑' ρ, term ρ) ≤ _ at bound
  have widthPos : 0 < width := by linarith
  have scaledNonneg (ρ : zeros.carrier) : 0 ≤ (1 / π) * term ρ := by
    unfold term
    positivity
  have scaledTerm (ρ : zeros.carrier) :
      (zeros.mult ρ : ℝ≥0∞) * poissonDensityENN width (x + ρ.val.im) =
        ENNReal.ofReal ((1 / π) * term ρ) := by
    rw [poissonDensityENN, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold normalizedPoissonDensity term
    rw [sub_neg_eq_add, add_comm ρ.val.im x, add_comm (width ^ 2), div_eq_mul_inv, mul_inv_rev]
    ring
  have realUpper : 2 * (∑' ρ, term ρ) ≤ ell + 0.2 + log (4 + |x|) + log (width / base) := by
    rw [abs_neg] at bound
    linarith only [bound.2, conductorUpper]
  change (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ≥0∞) * poissonDensityENN width (x + ρ.val.im)) ≤ _
  simp_rw [scaledTerm]
  rw [← ENNReal.ofReal_tsum_of_nonneg scaledNonneg (bound.1.mul_left (1 / π)), tsum_mul_left,
    show (1 / π) * (∑' ρ, term ρ) = (2 * (∑' ρ, term ρ)) / (2 * π) by
      field_simp [Real.pi_ne_zero]]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right realUpper (by positivity))

private theorem poissonEnvelope_mass_nonneg {E : ℝ → ℝ} (E_nonneg : ∀ x, 0 ≤ E x) :
    0 ≤ poissonEnvelopeMass E := by
  unfold poissonEnvelopeMass
  exact div_nonneg (integral_nonneg E_nonneg) (by positivity)

private theorem poissonEnvelope_charge_nonneg {E : ℝ → ℝ} {ell C : ℝ} (E_nonneg : ∀ x, 0 ≤ E x)
    (ellNonneg : 0 ≤ ell) (C_nonneg : 0 ≤ C) : 0 ≤ poissonEnvelopeCharge E ell C := by
  unfold poissonEnvelopeCharge
  refine add_nonneg C_nonneg (div_nonneg (integral_nonneg fun x => ?_) (by positivity))
  have logNonneg : 0 ≤ log (4 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
  exact mul_nonneg (E_nonneg x) (by linarith)

private theorem log_conductor_nonneg {q : ℕ} (conductor : 1 < q) : 0 ≤ Real.log q :=
  Real.log_nonneg (by exact_mod_cast conductor.le)

/-- The arbitrary-width zero-column bound with the exact mass and logarithmic growth terms. -/
theorem dirichlet_poisson_column_width_le [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {width base ell C Q : ℝ} (baseLower : 5 / 4 ≤ base) (baseUpper : base ≤ 5 / 2) (ordered : base ≤ width)
    {E : ℝ → ℝ} (E_measurable : Measurable E) (E_nonneg : ∀ x, 0 ≤ E x)
    (E_integrable : Integrable E) (E_charge_integrable : Integrable (fun x => E x * (ell + 0.2 + log (4 + |x|))))
    (conductorUpper : Real.log q ≤ ell) (C_nonneg : 0 ≤ C) (chargeUpper : poissonEnvelopeCharge E ell C ≤ Q)
    {column : ℝ → ℝ≥0∞} (columnUpper : ∀ y, column y ≤ ENNReal.ofReal C + dirichletZeroEnvelope conductor primitive E y) :
    (∫⁻ y : ℝ, poissonDensityENN width y * column y) ≤
      ENNReal.ofReal (Q + poissonEnvelopeMass E * log (width / base)) := by
  let zeros := LZeros (LSeam_of conductor primitive)
  let _ : Countable zeros.carrier := (zeroCarrier_countable zeros).to_subtype
  have widthPos : 0 < width := by linarith
  have basePos : 0 < base := by linarith
  have ellNonneg : 0 ≤ ell := (log_conductor_nonneg conductor).trans conductorUpper
  have widthRatioLower : 1 ≤ width / base :=
    (le_div_iff₀ basePos).2 (show 1 * base ≤ width by rwa [one_mul])
  have growthNonneg : 0 ≤ log (width / base) := Real.log_nonneg widthRatioLower
  let charge (x : ℝ) := E x * (ell + 0.2 + log (4 + |x|) + log (width / base)) / (2 * π)
  have rawCharge (x : ℝ) : charge x =
      (E x * (ell + 0.2 + log (4 + |x|)) + log (width / base) * E x) / (2 * π) := by
    unfold charge
    ring
  have chargeIntegrable : Integrable charge := by
    refine ((E_charge_integrable.add (E_integrable.const_mul (log (width / base)))).div_const (2 * π)).congr ?_
    exact Eventually.of_forall fun x => (rawCharge x).symm
  have logNonneg (x : ℝ) : 0 ≤ log (4 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
  have chargeNonneg (x : ℝ) : 0 ≤ charge x := by
    unfold charge
    have heightNonneg : 0 ≤ ell + 0.2 + log (4 + |x|) + log (width / base) :=
      add_nonneg (add_nonneg (add_nonneg ellNonneg (by norm_num)) (logNonneg x)) growthNonneg
    exact div_nonneg (mul_nonneg (E_nonneg x) heightNonneg) (mul_nonneg (by norm_num) pi_pos.le)
  have chargeIntegral : C + (∫ x : ℝ, charge x) =
      poissonEnvelopeCharge E ell C + poissonEnvelopeMass E * log (width / base) := by
    simp_rw [rawCharge]
    rw [integral_div, integral_add E_charge_integrable (E_integrable.const_mul _), integral_const_mul]
    unfold poissonEnvelopeCharge poissonEnvelopeMass
    ring
  have envelopeIntegral : (∫⁻ y : ℝ, poissonDensityENN width y * dirichletZeroEnvelope conductor primitive E y) =
      ∫⁻ x : ℝ, ENNReal.ofReal (E x) *
        (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ≥0∞) * poissonDensityENN width (x + ρ.val.im)) :=
    lintegral_mul_tsum_translate (fun ρ : zeros.carrier => ρ.val.im) (fun ρ => (zeros.mult ρ : ℝ≥0∞))
      (kernel := poissonDensityENN width) (envelope := fun x => ENNReal.ofReal (E x))
      (poissonDensityENN_measurable width) (ENNReal.measurable_ofReal.comp E_measurable)
  calc
    _ ≤ ∫⁻ y : ℝ, poissonDensityENN width y * (ENNReal.ofReal C + dirichletZeroEnvelope conductor primitive E y) :=
      lintegral_mono (fun y => mul_le_mul_of_nonneg_left (columnUpper y) zero_le)
    _ = ENNReal.ofReal C + (∫⁻ y : ℝ, poissonDensityENN width y * dirichletZeroEnvelope conductor primitive E y) := by
      simp_rw [mul_add]
      rw [lintegral_add_left ((poissonDensityENN_measurable width).mul_const (ENNReal.ofReal C)),
        lintegral_mul_const _ (poissonDensityENN_measurable width), poissonDensityENN_lintegral widthPos, one_mul]
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal (∫ x : ℝ, charge x) := by
      rw [envelopeIntegral, ofReal_integral_eq_lintegral_ofReal chargeIntegrable (Eventually.of_forall chargeNonneg)]
      apply add_le_add le_rfl
      apply lintegral_mono
      intro x
      calc
        _ ≤ ENNReal.ofReal (E x) * ENNReal.ofReal ((ell + 0.2 + log (4 + |x|) + log (width / base)) / (2 * π)) :=
          mul_le_mul_of_nonneg_left
            (dirichlet_poisson_spectral_upper χ conductor primitive baseLower baseUpper ordered conductorUpper x) zero_le
        _ = _ := by
          rw [← ENNReal.ofReal_mul (E_nonneg x)]
          apply congrArg ENNReal.ofReal
          unfold charge
          ring
    _ = ENNReal.ofReal (poissonEnvelopeCharge E ell C + poissonEnvelopeMass E * log (width / base)) := by
      rw [← ENNReal.ofReal_add C_nonneg (integral_nonneg chargeNonneg), chargeIntegral]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (add_le_add_left chargeUpper _)

/-- One Mellin denominator with its fractional modifier and `dy/(2π)` normalization. -/
def poissonMellinDensity (d t y : ℝ) : ℝ := exp (t * poissonLogWidth d y) / (2 * π * (y ^ 2 + d ^ 2))

private theorem poissonWidthWeight_nonneg {d t w : ℝ} (dPos : 0 < d) (tNonneg : 0 ≤ t) (wPos : 0 < w) :
    0 ≤ poissonWidthWeight d t w := by
  unfold poissonWidthWeight
  exact div_nonneg (mul_nonneg tNonneg (Real.rpow_nonneg (by positivity) _)) (by positivity)

theorem poissonMellinDensity_nonneg {d : ℝ} (dPos : 0 < d) (t y : ℝ) :
    0 ≤ poissonMellinDensity d t y := by
  unfold poissonMellinDensity
  positivity

/-- The height logarithm's real argument has the uniform factor used for both R009 widths. -/
theorem poissonLogWidth_height_le {d : ℝ} (dPos : 0 < d) (dUpper : d ≤ 5 / 2) (y : ℝ) :
    4 + |y| ≤ 4.72 * exp (poissonLogWidth d y) := by
  have insidePos : 0 < 1 + y ^ 2 / d ^ 2 := by positivity
  have exponentSquare : (exp (poissonLogWidth d y)) ^ 2 = 1 + y ^ 2 / d ^ 2 := by
    rw [← exp_nat_mul, show (2 : ℕ) * poissonLogWidth d y = log (1 + y ^ 2 / d ^ 2) by
      unfold poissonLogWidth
      norm_num
      ring, exp_log insidePos]
  have difference : (16 + d ^ 2) * (1 + y ^ 2 / d ^ 2) - (4 + |y|) ^ 2 =
      (d - 4 * |y| / d) ^ 2 := by
    rw [← sq_abs y]
    field_simp [dPos.ne']
    ring
  have first : (4 + |y|) ^ 2 ≤ (16 + d ^ 2) * (1 + y ^ 2 / d ^ 2) := by
    linarith only [difference, sq_nonneg (d - 4 * |y| / d)]
  have coefficient : 16 + d ^ 2 ≤ (4.72 : ℝ) ^ 2 := by
    linarith only [pow_le_pow_left₀ dPos.le dUpper 2]
  have squareBound : (4 + |y|) ^ 2 ≤ (4.72 * exp (poissonLogWidth d y)) ^ 2 := by
    rw [mul_pow, exponentSquare]
    exact first.trans (mul_le_mul_of_nonneg_right coefficient insidePos.le)
  by_contra contrary
  have strict := pow_lt_pow_left₀ (lt_of_not_ge contrary)
    (show 0 ≤ 4.72 * exp (poissonLogWidth d y) by positivity) (by norm_num : 2 ≠ 0)
  exact (not_lt_of_ge squareBound) strict

private theorem poissonWidthWeight_lintegral_linear {d t Q J : ℝ} (dPos : 0 < d)
    (tNonneg : 0 ≤ t) (tLtOne : t < 1) (Q_nonneg : 0 ≤ Q) (J_nonneg : 0 ≤ J) :
    (∫⁻ w in Ioi d, ENNReal.ofReal (poissonWidthWeight d t w) * ENNReal.ofReal (Q + J * log (w / d))) =
      ENNReal.ofReal (Q * (t / (2 * d * (1 - t))) + J * (t / (2 * d * (1 - t) ^ 2))) := by
  have integrable := poissonWidthWeight_integrable dPos tLtOne
  have logIntegrable := poissonWidthWeight_log_integrable dPos tLtOne
  have integrandEq (w : ℝ) : poissonWidthWeight d t w * (Q + J * log (w / d)) =
      Q * poissonWidthWeight d t w + J * (poissonWidthWeight d t w * log (w / d)) := by ring
  have productIntegrable : IntegrableOn (fun w => poissonWidthWeight d t w * (Q + J * log (w / d))) (Ioi d) :=
    ((integrable.const_mul Q).add (logIntegrable.const_mul J)).congr (Eventually.of_forall fun w =>
      (integrandEq w).symm)
  have productNonneg : 0 ≤ᵐ[volume.restrict (Ioi d)] fun w => poissonWidthWeight d t w * (Q + J * log (w / d)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
    have logNonneg : 0 ≤ log (w / d) := Real.log_nonneg ((le_div_iff₀ dPos).2 (by simpa using hw.le))
    exact mul_nonneg (poissonWidthWeight_nonneg dPos tNonneg (dPos.trans hw))
      (add_nonneg Q_nonneg (mul_nonneg J_nonneg logNonneg))
  calc
    _ = ∫⁻ w in Ioi d, ENNReal.ofReal (poissonWidthWeight d t w * (Q + J * log (w / d))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
      rw [ENNReal.ofReal_mul (poissonWidthWeight_nonneg dPos tNonneg (dPos.trans hw))]
    _ = ENNReal.ofReal (∫ w in Ioi d, poissonWidthWeight d t w * (Q + J * log (w / d))) :=
      (ofReal_integral_eq_lintegral_ofReal productIntegrable productNonneg).symm
    _ = _ := by
      simp_rw [integrandEq]
      rw [integral_add (integrable.const_mul Q) (logIntegrable.const_mul J), integral_const_mul,
        integral_const_mul, poissonWidthWeight_integral dPos tLtOne, poissonWidthWeight_log_integral dPos tLtOne]

private theorem poissonMellinDensity_ofReal_le_width_mixture {d t : ℝ} (dPos : 0 < d)
    (tNonneg : 0 ≤ t) (tLtOne : t < 1) (y : ℝ) :
    ENNReal.ofReal (poissonMellinDensity d t y) ≤
      ENNReal.ofReal (1 / (2 * d)) * poissonDensityENN d y +
        ∫⁻ w in Ioi d, ENNReal.ofReal (poissonWidthWeight d t w) * poissonDensityENN w y := by
  have productMeasurable : Measurable (fun w => poissonWidthWeight d t w * normalizedPoissonDensity w y) := by
    unfold poissonWidthWeight normalizedPoissonDensity
    fun_prop
  have productNonneg : 0 ≤ᵐ[volume.restrict (Ioi d)] fun w => poissonWidthWeight d t w * normalizedPoissonDensity w y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
    exact mul_nonneg (poissonWidthWeight_nonneg dPos tNonneg (dPos.trans hw))
      (normalizedPoissonDensity_nonneg (dPos.trans hw) y)
  have realToENN : ENNReal.ofReal (∫ w in Ioi d, poissonWidthWeight d t w * normalizedPoissonDensity w y) ≤
      ∫⁻ w in Ioi d, ENNReal.ofReal (poissonWidthWeight d t w) * poissonDensityENN w y := by
    rw [integral_eq_lintegral_of_nonneg_ae productNonneg productMeasurable.aestronglyMeasurable]
    refine ENNReal.ofReal_toReal_le.trans_eq ?_
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
    rw [poissonDensityENN, ENNReal.ofReal_mul (poissonWidthWeight_nonneg dPos tNonneg (dPos.trans hw))]
  have baseEq : ENNReal.ofReal (normalizedPoissonDensity d y / (2 * d)) =
      ENNReal.ofReal (1 / (2 * d)) * poissonDensityENN d y := by
    rw [poissonDensityENN, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have baseNonneg := div_nonneg (normalizedPoissonDensity_nonneg dPos y) (by positivity : 0 ≤ 2 * d)
  calc
    _ ≤ ENNReal.ofReal (normalizedPoissonDensity d y / (2 * d) +
          ∫ w in Ioi d, poissonWidthWeight d t w * normalizedPoissonDensity w y) :=
      ENNReal.ofReal_le_ofReal (mellin_weight_le_poisson_width_integral dPos tNonneg tLtOne y)
    _ ≤ _ := by
      rw [ENNReal.ofReal_add baseNonneg (integral_nonneg_of_ae productNonneg), baseEq]
      exact add_le_add le_rfl realToENN

/-- Tonelli turns an affine bound in the log width into the two exact width moments. -/
theorem poissonMellin_lintegral_le {d t Q J : ℝ} (dPos : 0 < d) (tNonneg : 0 ≤ t) (tLtOne : t < 1)
    (Q_nonneg : 0 ≤ Q) (J_nonneg : 0 ≤ J) {column : ℝ → ℝ≥0∞} (columnMeasurable : Measurable column)
    (widthBound : ∀ w, d ≤ w → (∫⁻ y : ℝ, poissonDensityENN w y * column y) ≤
      ENNReal.ofReal (Q + J * log (w / d))) :
    (∫⁻ y : ℝ, ENNReal.ofReal (poissonMellinDensity d t y) * column y) ≤
      ENNReal.ofReal ((Q / (1 - t) + t * J / (1 - t) ^ 2) / (2 * d)) := by
  let widthWeight (w : ℝ) := ENNReal.ofReal (poissonWidthWeight d t w)
  have weightMeasurable : Measurable widthWeight := by
    unfold widthWeight poissonWidthWeight
    fun_prop
  have densityWidthMeasurable (y : ℝ) : Measurable (fun w => poissonDensityENN w y) := by
    unfold poissonDensityENN normalizedPoissonDensity
    fun_prop
  let mixed (y w : ℝ) := widthWeight w * (poissonDensityENN w y * column y)
  have mixedMeasurable : Measurable (Function.uncurry mixed) := by
    unfold Function.uncurry mixed poissonDensityENN normalizedPoissonDensity
    fun_prop
  have swap : (∫⁻ y : ℝ, (∫⁻ w in Ioi d, widthWeight w * poissonDensityENN w y) * column y) =
      ∫⁻ w in Ioi d, widthWeight w * (∫⁻ y : ℝ, poissonDensityENN w y * column y) := by
    calc
      _ = ∫⁻ y : ℝ, ∫⁻ w in Ioi d, mixed y w := by
        apply lintegral_congr
        intro y
        have integrandMeasurable : Measurable (fun w => widthWeight w * poissonDensityENN w y) :=
          weightMeasurable.mul (densityWidthMeasurable y)
        rw [← lintegral_mul_const (column y) integrandMeasurable]
        apply lintegral_congr
        intro w
        exact mul_assoc _ _ _
      _ = ∫⁻ w in Ioi d, ∫⁻ y : ℝ, mixed y w := lintegral_lintegral_swap mixedMeasurable.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro w
        exact lintegral_const_mul _ ((poissonDensityENN_measurable w).mul columnMeasurable)
  have atomBound := widthBound d le_rfl
  rw [div_self dPos.ne', log_one, mul_zero, add_zero] at atomBound
  have atomMeasurable : Measurable (fun y => poissonDensityENN d y * column y) :=
    (poissonDensityENN_measurable d).mul columnMeasurable
  have weightedAtomMeasurable : Measurable (fun y => ENNReal.ofReal (1 / (2 * d)) *
      (poissonDensityENN d y * column y)) :=
    measurable_const.mul atomMeasurable
  have oneSubPos : 0 < 1 - t := sub_pos.mpr tLtOne
  calc
    _ ≤ ∫⁻ y : ℝ, (ENNReal.ofReal (1 / (2 * d)) * poissonDensityENN d y +
          ∫⁻ w in Ioi d, widthWeight w * poissonDensityENN w y) * column y :=
      lintegral_mono (fun y =>
        mul_le_mul_of_nonneg_right (poissonMellinDensity_ofReal_le_width_mixture dPos tNonneg tLtOne y) zero_le)
    _ = ENNReal.ofReal (1 / (2 * d)) * (∫⁻ y : ℝ, poissonDensityENN d y * column y) +
          (∫⁻ w in Ioi d, widthWeight w * (∫⁻ y : ℝ, poissonDensityENN w y * column y)) := by
      simp_rw [add_mul, mul_assoc]
      rw [lintegral_add_left weightedAtomMeasurable, lintegral_const_mul _ atomMeasurable, swap]
    _ ≤ ENNReal.ofReal (1 / (2 * d)) * ENNReal.ofReal Q +
          (∫⁻ w in Ioi d, widthWeight w * ENNReal.ofReal (Q + J * log (w / d))) := by
      refine add_le_add (mul_le_mul_of_nonneg_left atomBound zero_le) (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
      exact mul_le_mul_of_nonneg_left (widthBound w hw.le) zero_le
    _ = _ := by
      rw [poissonWidthWeight_lintegral_linear dPos tNonneg tLtOne Q_nonneg J_nonneg,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * d)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp [dPos.ne', oneSubPos.ne']
      ring

/-- The two R009 Mellin denominators, each carrying its own fractional modifier. -/
def r009PoissonMellinDensity (t y : ℝ) : ℝ :=
  (8 / 13) * poissonMellinDensity (sqrt 3) t y + (5 / 13) * poissonMellinDensity (5 / 2) t y

theorem r009PoissonMellinDensity_nonneg (t y : ℝ) : 0 ≤ r009PoissonMellinDensity t y := by
  unfold r009PoissonMellinDensity
  exact add_nonneg
    (mul_nonneg (by norm_num) (poissonMellinDensity_nonneg (Real.sqrt_pos.2 (by norm_num)) t y))
    (mul_nonneg (by norm_num) (poissonMellinDensity_nonneg (by norm_num) t y))

/-- The positive two-width Mellin bound for the actual Dirichlet zero column. -/
theorem r009_dirichlet_poisson_mellin_lintegral_le [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {t ell C Q : ℝ} (tNonneg : 0 ≤ t) (tLtOne : t < 1)
    {E : ℝ → ℝ} (E_measurable : Measurable E) (E_nonneg : ∀ x, 0 ≤ E x)
    (E_integrable : Integrable E) (E_charge_integrable : Integrable (fun x => E x * (ell + 0.2 + log (4 + |x|))))
    (conductorUpper : Real.log q ≤ ell) (C_nonneg : 0 ≤ C) (chargeUpper : poissonEnvelopeCharge E ell C ≤ Q)
    {column : ℝ → ℝ≥0∞} (columnMeasurable : Measurable column)
    (columnUpper : ∀ y, column y ≤ ENNReal.ofReal C + dirichletZeroEnvelope conductor primitive E y) :
    (∫⁻ y : ℝ, ENNReal.ofReal (r009PoissonMellinDensity t y) * column y) ≤
      ENNReal.ofReal (((1 + 4 / sqrt 3) / 13) *
        (Q / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2)) := by
  have Q_nonneg : 0 ≤ Q :=
    (poissonEnvelope_charge_nonneg E_nonneg ((log_conductor_nonneg conductor).trans conductorUpper) C_nonneg).trans chargeUpper
  have J_nonneg := poissonEnvelope_mass_nonneg E_nonneg
  have rootPos : 0 < sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have rootLower : (5 / 4 : ℝ) ≤ sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have rootUpper : sqrt (3 : ℝ) ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have widthBound {d : ℝ} (dLower : 5 / 4 ≤ d) (dUpper : d ≤ 5 / 2) (w : ℝ) (ordered : d ≤ w) :=
    dirichlet_poisson_column_width_le χ conductor primitive dLower dUpper ordered E_measurable E_nonneg
      E_integrable E_charge_integrable conductorUpper C_nonneg chargeUpper columnUpper
  have left := poissonMellin_lintegral_le rootPos tNonneg tLtOne Q_nonneg J_nonneg columnMeasurable
    (widthBound rootLower rootUpper)
  have right := poissonMellin_lintegral_le (show (0 : ℝ) < 5 / 2 by norm_num) tNonneg tLtOne Q_nonneg J_nonneg
    columnMeasurable (widthBound (by norm_num) le_rfl)
  have densityMeasurable (d : ℝ) : Measurable (fun y => ENNReal.ofReal (poissonMellinDensity d t y) * column y) := by
    unfold poissonMellinDensity poissonLogWidth
    fun_prop
  have weightedDensityMeasurable : Measurable (fun y => ENNReal.ofReal (8 / 13) *
      (ENNReal.ofReal (poissonMellinDensity (sqrt 3) t y) * column y)) :=
    measurable_const.mul (densityMeasurable (sqrt 3))
  have split (y : ℝ) : ENNReal.ofReal (r009PoissonMellinDensity t y) * column y =
      ENNReal.ofReal (8 / 13) * (ENNReal.ofReal (poissonMellinDensity (sqrt 3) t y) * column y) +
      ENNReal.ofReal (5 / 13) * (ENNReal.ofReal (poissonMellinDensity (5 / 2) t y) * column y) := by
    unfold r009PoissonMellinDensity
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (poissonMellinDensity_nonneg rootPos t y))
      (mul_nonneg (by norm_num) (poissonMellinDensity_nonneg (by norm_num) t y)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8 / 13),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 13), add_mul, mul_assoc, mul_assoc]
  let common := Q / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2
  have oneSubPos : 0 < 1 - t := sub_pos.mpr tLtOne
  have commonNonneg : 0 ≤ common := by unfold common; positivity
  calc
    _ = ENNReal.ofReal (8 / 13) * (∫⁻ y : ℝ, ENNReal.ofReal (poissonMellinDensity (sqrt 3) t y) * column y) +
        ENNReal.ofReal (5 / 13) * (∫⁻ y : ℝ, ENNReal.ofReal (poissonMellinDensity (5 / 2) t y) * column y) := by
      simp_rw [split]
      rw [lintegral_add_left weightedDensityMeasurable,
        lintegral_const_mul _ (densityMeasurable (sqrt 3)), lintegral_const_mul _ (densityMeasurable (5 / 2))]
    _ ≤ ENNReal.ofReal (8 / 13) * ENNReal.ofReal (common / (2 * sqrt 3)) +
        ENNReal.ofReal (5 / 13) * ENNReal.ofReal (common / (2 * (5 / 2 : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left left zero_le) (mul_le_mul_of_nonneg_left right zero_le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8 / 13),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 13),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      change ((8 : ℝ) / 13) * (common / (2 * sqrt 3)) + (5 / 13) * (common / (2 * (5 / 2 : ℝ))) =
        ((1 + 4 / sqrt 3) / 13) * common
      field_simp [rootPos.ne']
      ring

/-- The R009 Mellin estimate as a finite integral of a nonnegative real column. -/
theorem r009_dirichlet_poisson_mellin_integral_le [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    {t ell C Q : ℝ} (tNonneg : 0 ≤ t) (tLtOne : t < 1)
    {E : ℝ → ℝ} (E_measurable : Measurable E) (E_nonneg : ∀ x, 0 ≤ E x)
    (E_integrable : Integrable E) (E_charge_integrable : Integrable (fun x => E x * (ell + 0.2 + log (4 + |x|))))
    (conductorUpper : Real.log q ≤ ell) (C_nonneg : 0 ≤ C) (chargeUpper : poissonEnvelopeCharge E ell C ≤ Q)
    {column : ℝ → ℝ} (columnMeasurable : Measurable column) (columnNonneg : ∀ y, 0 ≤ column y)
    (columnUpper : ∀ y, ENNReal.ofReal (column y) ≤ ENNReal.ofReal C + dirichletZeroEnvelope conductor primitive E y) :
    Integrable (fun y => r009PoissonMellinDensity t y * column y) ∧
      (∫ y : ℝ, r009PoissonMellinDensity t y * column y) ≤
        ((1 + 4 / sqrt 3) / 13) * (Q / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2) := by
  have estimate := r009_dirichlet_poisson_mellin_lintegral_le χ conductor primitive tNonneg tLtOne
    E_measurable E_nonneg E_integrable E_charge_integrable conductorUpper C_nonneg chargeUpper
    (ENNReal.measurable_ofReal.comp columnMeasurable) columnUpper
  have integrandMeasurable : Measurable (fun y => r009PoissonMellinDensity t y * column y) := by
    unfold r009PoissonMellinDensity poissonMellinDensity poissonLogWidth
    fun_prop
  have integrandNonneg (y : ℝ) : 0 ≤ r009PoissonMellinDensity t y * column y :=
    mul_nonneg (r009PoissonMellinDensity_nonneg t y) (columnNonneg y)
  have factored (y : ℝ) : ENNReal.ofReal (r009PoissonMellinDensity t y) * ENNReal.ofReal (column y) =
      ENNReal.ofReal (r009PoissonMellinDensity t y * column y) :=
    (ENNReal.ofReal_mul (r009PoissonMellinDensity_nonneg t y)).symm
  change (∫⁻ y : ℝ, ENNReal.ofReal (r009PoissonMellinDensity t y) * ENNReal.ofReal (column y)) ≤ _ at estimate
  simp_rw [factored] at estimate
  have integrable : Integrable (fun y => r009PoissonMellinDensity t y * column y) :=
    ⟨integrandMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall integrandNonneg)).2
      (estimate.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal integrable (Eventually.of_forall integrandNonneg)] at estimate
  have Q_nonneg : 0 ≤ Q :=
    (poissonEnvelope_charge_nonneg E_nonneg ((log_conductor_nonneg conductor).trans conductorUpper) C_nonneg).trans chargeUpper
  have J_nonneg := poissonEnvelope_mass_nonneg E_nonneg
  have oneSubPos : 0 < 1 - t := sub_pos.mpr tLtOne
  have rhsNonneg : 0 ≤ ((1 + 4 / sqrt (3 : ℝ)) / 13) *
      (Q / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2) := by positivity
  have compared := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).2 estimate
  rw [ENNReal.toReal_ofReal (integral_nonneg integrandNonneg), ENNReal.toReal_ofReal rhsNonneg] at compared
  exact ⟨integrable, compared⟩

#print axioms lintegral_mul_tsum_translate
#print axioms ofReal_le_dirichlet_zeroColumn
#print axioms dirichlet_poisson_column_width_le
#print axioms poissonLogWidth_height_le
#print axioms poissonMellin_lintegral_le
#print axioms r009_dirichlet_poisson_mellin_lintegral_le
#print axioms r009_dirichlet_poisson_mellin_integral_le

end

end ChenSections.MiddleRevised
