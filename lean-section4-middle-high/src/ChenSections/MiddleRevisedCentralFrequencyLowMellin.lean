import ChenSections.MiddleRevisedCentralFrequencyKernel
import ChenSections.SectionFourQuadraticIntegral

namespace ChenSections.MiddleRevised

open Real MeasureTheory Filter

noncomputable section

/-- The two long columns can be charged by an exponential at either Poisson width. -/
theorem commonFrequency_longColumn_sq_le {width t ell offset slope column : ℝ}
    (widthPositive : 0 < width) (widthUpper : width ≤ 5 / 2) (slopeNonnegative : 0 ≤ slope)
    (offsetAtCutNonnegative : 0 ≤ offset + slope * (ell + log 4.72))
    (slopeBound : 2 * slope ≤ t * (offset + slope * (ell + log 4.72)))
    (height : ℝ) (columnNonnegative : 0 ≤ column)
    (columnUpper : column ≤ offset + slope * (ell + log (4 + |height|))) :
    column ^ 2 ≤ (offset + slope * (ell + log 4.72)) ^ 2 * exp (t * poissonLogWidth width height) := by
  let atCut := offset + slope * (ell + log 4.72)
  let logWidth := poissonLogWidth width height
  have logWidthNonnegative : 0 ≤ logWidth := by
    unfold logWidth poissonLogWidth
    exact mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))))
  have logHeight := log_le_log (by positivity : 0 < 4 + |height|)
    (poissonLogWidth_height_le widthPositive widthUpper height)
  rw [log_mul (by norm_num : (4.72 : ℝ) ≠ 0) (exp_pos _).ne', log_exp] at logHeight
  have columnAffine : column ≤ atCut + slope * logWidth := by
    refine columnUpper.trans ?_
    have upper := mul_le_mul_of_nonneg_left (add_le_add_right logHeight ell) slopeNonnegative
    dsimp only [atCut, logWidth]
    linarith only [upper]
  have affineExponential : atCut + slope * logWidth ≤ atCut * exp (t * logWidth / 2) := by
    have linear := mul_nonneg (sub_nonneg.mpr slopeBound) logWidthNonnegative
    have exponential := mul_le_mul_of_nonneg_left (add_one_le_exp (t * logWidth / 2)) offsetAtCutNonnegative
    change 0 ≤ (t * atCut - 2 * slope) * logWidth at linear
    change atCut * (t * logWidth / 2 + 1) ≤ atCut * exp (t * logWidth / 2) at exponential
    nlinarith only [linear, exponential]
  calc
    _ ≤ (atCut * exp (t * logWidth / 2)) ^ 2 :=
      pow_le_pow_left₀ columnNonnegative (columnAffine.trans affineExponential) 2
    _ = _ := by
      rw [mul_pow, pow_two (exp _), ← exp_add]
      congr 2
      ring

private theorem poissonMellinDensity_lowColumn_le {width t ell offset slope column : ℝ}
    (widthPositive : 0 < width) (widthUpper : width ≤ 5 / 2) (slopeNonnegative : 0 ≤ slope)
    (offsetAtCutNonnegative : 0 ≤ offset + slope * (ell + log 4.72))
    (slopeBound : 2 * slope ≤ t * (offset + slope * (ell + log 4.72)))
    (height : ℝ) (columnNonnegative : 0 ≤ column)
    (columnUpper : column ≤ offset + slope * (ell + log (4 + |height|))) :
    poissonMellinDensity width 0 height * column ^ 2 ≤
      (offset + slope * (ell + log 4.72)) ^ 2 * poissonMellinDensity width t height := by
  have columnSquare := commonFrequency_longColumn_sq_le widthPositive widthUpper slopeNonnegative
    offsetAtCutNonnegative slopeBound height columnNonnegative columnUpper
  unfold poissonMellinDensity
  simp only [zero_mul, exp_zero]
  calc
    _ ≤ (1 / (2 * π * (height ^ 2 + width ^ 2))) *
        ((offset + slope * (ell + log 4.72)) ^ 2 * exp (t * poissonLogWidth width height)) :=
      mul_le_mul_of_nonneg_left columnSquare (by positivity)
    _ = _ := by ring

/-- The low physical `MHH` integral, including its ordered coefficient `1/4`,
is controlled by one short-column Poisson estimate. -/
theorem commonFrequency_lowMellin_integral_le [GeneralizedRiemannHypothesis]
    {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {length t ell offset slope Cstar Q : ℝ} (lengthLower : 90 ≤ length)
    (tNonnegative : 0 ≤ t) (tSmall : t < 1) (slopeNonnegative : 0 ≤ slope)
    (offsetAtCutNonnegative : 0 ≤ offset + slope * (ell + log 4.72))
    (slopeBound : 2 * slope ≤ t * (offset + slope * (ell + log 4.72)))
    {E : ℝ → ℝ} (envelopeMeasurable : Measurable E) (envelopeNonnegative : ∀ x, 0 ≤ E x)
    (envelopeIntegrable : Integrable E)
    (chargeIntegrable : Integrable (fun x => E x * (ell + 0.2 + log (4 + |x|))))
    (conductorUpper : log f ≤ ell) (CstarNonnegative : 0 ≤ Cstar)
    (chargeUpper : poissonEnvelopeCharge E ell Cstar ≤ Q)
    {shortColumn longColumn : ℝ → ℝ} (shortMeasurable : Measurable shortColumn)
    (longMeasurable : Measurable longColumn) (shortNonnegative : ∀ y, 0 ≤ shortColumn y)
    (longNonnegative : ∀ y, 0 ≤ longColumn y)
    (shortUpper : ∀ y, ENNReal.ofReal (shortColumn y) ≤
      ENNReal.ofReal Cstar + dirichletZeroEnvelope conductor primitive E y)
    (longUpper : ∀ y, longColumn y ≤ offset + slope * (ell + log (4 + |y|))) :
    let integrand := fun y => (1 / 4) *
      (‖SectionFour.QuadraticMellin.transform length (LowerSwitchedProofMellin.critical y)‖ / (2 * π)) *
      shortColumn y * longColumn y ^ 2
    Integrable integrand ∧
      (∫ y : ℝ, integrand y) ≤ ((1 + 4 / sqrt 3) / 13) * (offset + slope * (ell + log 4.72)) ^ 2 / 4 *
        (Q / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2) := by
  let atCut := offset + slope * (ell + log 4.72)
  let integrand := fun y => (1 / 4) *
    (‖SectionFour.QuadraticMellin.transform length (LowerSwitchedProofMellin.critical y)‖ / (2 * π)) *
    shortColumn y * longColumn y ^ 2
  have integrated := r009_dirichlet_poisson_mellin_integral_le χ conductor primitive tNonnegative tSmall
    envelopeMeasurable envelopeNonnegative envelopeIntegrable chargeIntegrable conductorUpper
    CstarNonnegative chargeUpper shortMeasurable shortNonnegative shortUpper
  have rootPositive : 0 < sqrt (3 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rootUpper : sqrt (3 : ℝ) ≤ 5 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have pointwise (y : ℝ) : integrand y ≤ (atCut ^ 2 / 4) * (r009PoissonMellinDensity t y * shortColumn y) := by
    have left := poissonMellinDensity_lowColumn_le rootPositive rootUpper slopeNonnegative
      offsetAtCutNonnegative slopeBound y (longNonnegative y) (longUpper y)
    have right := poissonMellinDensity_lowColumn_le (show (0 : ℝ) < 5 / 2 by norm_num) le_rfl slopeNonnegative
      offsetAtCutNonnegative slopeBound y (longNonnegative y) (longUpper y)
    have quadratic : r009PoissonMellinDensity 0 y * longColumn y ^ 2 ≤ atCut ^ 2 * r009PoissonMellinDensity t y := by
      calc
        _ = (8 / 13) * (poissonMellinDensity (sqrt 3) 0 y * longColumn y ^ 2) +
            (5 / 13) * (poissonMellinDensity (5 / 2) 0 y * longColumn y ^ 2) := by
          unfold r009PoissonMellinDensity
          ring
        _ ≤ (8 / 13) * (atCut ^ 2 * poissonMellinDensity (sqrt 3) t y) +
            (5 / 13) * (atCut ^ 2 * poissonMellinDensity (5 / 2) t y) :=
          add_le_add (mul_le_mul_of_nonneg_left left (by norm_num)) (mul_le_mul_of_nonneg_left right (by norm_num))
        _ = _ := by unfold r009PoissonMellinDensity; ring
    calc
      _ ≤ (1 / 4) * r009PoissonMellinDensity 0 y * shortColumn y * longColumn y ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (commonFrequency_mellinKernel_le lengthLower y)
            (by norm_num)) (shortNonnegative y)) (sq_nonneg _)
      _ = (1 / 4) * shortColumn y * (r009PoissonMellinDensity 0 y * longColumn y ^ 2) := by ring
      _ ≤ (1 / 4) * shortColumn y * (atCut ^ 2 * r009PoissonMellinDensity t y) :=
        mul_le_mul_of_nonneg_left quadratic (mul_nonneg (by norm_num) (shortNonnegative y))
      _ = _ := by ring
  have measurable : Measurable integrand :=
    ((measurable_const.mul ((SectionFour.QuadraticMellin.continuous_transform length).norm.measurable.div_const _)).mul
      shortMeasurable).mul (longMeasurable.pow_const _)
  have integrandNonnegative (y : ℝ) : 0 ≤ integrand y :=
    mul_nonneg (mul_nonneg (by positivity) (shortNonnegative y)) (sq_nonneg _)
  have majorant := integrated.1.const_mul (atCut ^ 2 / 4)
  have integrable : Integrable integrand := by
    refine majorant.mono' measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integrandNonnegative y)]
    exact pointwise y
  refine ⟨integrable, ?_⟩
  calc
    _ ≤ ∫ y : ℝ, (atCut ^ 2 / 4) * (r009PoissonMellinDensity t y * shortColumn y) :=
      integral_mono integrable majorant pointwise
    _ = (atCut ^ 2 / 4) * (∫ y : ℝ, r009PoissonMellinDensity t y * shortColumn y) := by
      rw [integral_const_mul]
    _ ≤ (atCut ^ 2 / 4) * (((1 + 4 / sqrt 3) / 13) *
        (Q / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2)) :=
      mul_le_mul_of_nonneg_left integrated.2 (by positivity)
    _ = _ := by unfold atCut; ring

#print axioms commonFrequency_longColumn_sq_le
#print axioms commonFrequency_lowMellin_integral_le

end

end ChenSections.MiddleRevised
