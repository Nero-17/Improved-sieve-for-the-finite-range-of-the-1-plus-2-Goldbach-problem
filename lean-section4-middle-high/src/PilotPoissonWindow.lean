import PilotPoissonMeasure
import PilotPoissonChernoff
import ChenSections.MiddleRevisedPoissonEnvelopeIntegrals
import ChenSections.MiddleRevisedPoissonSlopeCore

namespace UnifiedSievePilot

open ChenSections.MiddleRevised ChenSections.Section4Spectrum ChenSections.DirichletWindowFormula
open Filter MeasureTheory Real Zeta23 Zeta23.ThmE
open scoped ENNReal

noncomputable section

/-- The lower fraction of each short-prime band in the switched pilot. -/
def pilotPoissonBandStart (upperBand : Bool) : ℝ :=
  if upperBand then 77 / 288 else 3 / 32

private theorem pilotPoissonBandPlateau (upperBand : Bool) :
    (65 : ℝ) / 192 ≤ 1 - pilotPoissonBandStart upperBand - 31 / 96 := by
  cases upperBand <;> norm_num [pilotPoissonBandStart]

/-- The upper long-prime hat for the original rising ramp in one short band. -/
def pilotPoissonWindow (length : ℝ) (upperBand : Bool) (positive : 0 < length) : Window where
  left := (31 / 96) * length
  first := (65 / 192) * length
  last := (1 - pilotPoissonBandStart upperBand - 31 / 96) * length
  right := (1 - pilotPoissonBandStart upperBand - 31 / 96) * length + 1
  positive := by positivity
  lower := mul_lt_mul_of_pos_right (by norm_num) positive
  plateau := mul_le_mul_of_nonneg_right (pilotPoissonBandPlateau upperBand) positive.le
  upper := lt_add_of_pos_right _ zero_lt_one

/-- A short prime in the band leaves at most this much room for either long prime. -/
theorem pilotPoissonWindow_covers {length short long otherLong : ℝ} (upperBand : Bool)
    (positive : 0 < length) (shortLower : pilotPoissonBandStart upperBand * length ≤ short)
    (otherLongLower : (31 / 96) * length ≤ otherLong)
    (budget : short + long + otherLong ≤ length) :
    long ≤ (pilotPoissonWindow length upperBand positive).last := by
  change long ≤ (1 - pilotPoissonBandStart upperBand - 31 / 96) * length
  linarith only [shortLower, otherLongLower, budget]

/-- On the true long-prime support, the band hat retains the original rising ramp. -/
theorem pilotPoissonWindow_ramp_eq {length height : ℝ} (upperBand : Bool)
    (positive : 0 < length)
    (covered : height ≤ (pilotPoissonWindow length upperBand positive).last) :
    (pilotPoissonWindow length upperBand positive).ramp height =
      max 0 (min 1 ((height - (31 / 96) * length) / (((65 / 192) - (31 / 96)) * length))) := by
  let window := pilotPoissonWindow length upperBand positive
  have fall : 1 ≤ (window.right - height) / (window.right - window.last) :=
    (one_le_div (sub_pos.mpr window.upper)).2 (sub_le_sub_left covered _)
  unfold Window.ramp
  rw [← min_assoc, min_eq_left ((min_le_left _ _).trans fall)]
  change max 0 (min 1 ((height - (31 / 96) * length) /
    ((65 / 192) * length - (31 / 96) * length))) = _
  rw [sub_mul]

/-- The window's fall stays inside the explicit-formula cutoff throughout the sample. -/
theorem pilotPoissonWindow_right_le_length {length : ℝ} (upperBand : Bool)
    (lower : 46.43 ≤ length) :
    (pilotPoissonWindow length upperBand (by linarith)).right ≤ length := by
  cases upperBand <;> simp [pilotPoissonWindow, pilotPoissonBandStart] <;> linarith

def pilotPoissonWindowRemainder (window : Window) : ℝ :=
  longWindowAreaCap window * exp (-window.left / 2) / (1 - exp (-2 * window.left)) +
    window.primePowerFee

private theorem pilotPoissonWindow_area_pos (window : Window) : 0 < longWindowAreaCap window := by
  have leftPos := window.positive
  have firstPos := leftPos.trans window.lower
  have lastPos := firstPos.trans_le window.plateau
  have logNonneg : 0 ≤ log (window.last / window.first) :=
    Real.log_nonneg ((one_le_div firstPos).2 window.plateau)
  have rising := sub_pos.mpr window.lower
  have falling := sub_pos.mpr window.upper
  unfold longWindowAreaCap
  positivity

private theorem pilotPoissonWindow_coefficients_nonneg (window : Window) :
    0 ≤ longWindowAreaCap window ∧ 0 ≤ pilotPoissonWindowRemainder window := by
  have area := (pilotPoissonWindow_area_pos window).le
  have ratio : 1 ≤ window.right / window.left := by
    exact (one_le_div window.positive).2
      (window.lower.le.trans (window.plateau.trans window.upper.le))
  have leftPos := window.positive
  have rightPos := leftPos.trans_le
    (window.lower.le.trans (window.plateau.trans window.upper.le))
  have denominator : 0 < 1 - exp (-2 * window.left) := by
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [window.positive]))
  have tailDenominator : 0 < 1 - exp (-log 2 / 2) := by
    apply sub_pos.mpr (exp_lt_one_iff.mpr _)
    linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨area, ?_⟩
  unfold pilotPoissonWindowRemainder Window.primePowerFee
  have logNonneg := Real.log_nonneg ratio
  have leftFee : 0 ≤ ChenSections.Section4Windows.endpointError 0.44 (window.left / 2) := by
    unfold ChenSections.Section4Windows.endpointError
    positivity
  have rightFee : 0 ≤ ChenSections.Section4Windows.endpointError 0.48 (window.right / 2) := by
    unfold ChenSections.Section4Windows.endpointError
    positivity
  have fees : 0 ≤ ∑ j ∈ Finset.range 22, exponentFee window.left (j + 3) := by
    apply Finset.sum_nonneg
    intro j _
    exact exponentFee_nonneg _ (by omega)
  positivity

/-- Each envelope coefficient and the prime-power remainder can be frozen at
the left end. The rising width is proportional to the length in the new hat. -/
theorem pilotPoissonWindow_le_frozen {anchor length : ℝ} (upperBand : Bool)
    (anchorPos : 0 < anchor) (ordered : anchor ≤ length) :
    let frozen := pilotPoissonWindow anchor upperBand anchorPos
    let actual := pilotPoissonWindow length upperBand (anchorPos.trans_le ordered)
    longWindowAreaCap actual ≤ longWindowAreaCap frozen ∧
    2 / actual.first ≤ 2 / frozen.first ∧
    r009FrozenPoissonDecay actual ≤ r009FrozenPoissonDecay frozen ∧
    pilotPoissonWindowRemainder actual ≤ pilotPoissonWindowRemainder frozen := by
  let lastSlope := 1 - pilotPoissonBandStart upperBand - 31 / 96
  have lastSlopePos : 0 < lastSlope :=
    (by norm_num : (0 : ℝ) < 65 / 192).trans_le (pilotPoissonBandPlateau upperBand)
  have lengthPos := anchorPos.trans_le ordered
  let frozen := pilotPoissonWindow anchor upperBand anchorPos
  let actual := pilotPoissonWindow length upperBand lengthPos
  have leftOrdered : frozen.left ≤ actual.left := by
    exact mul_le_mul_of_nonneg_left ordered (by norm_num)
  have firstOrdered : frozen.first ≤ actual.first := by
    exact mul_le_mul_of_nonneg_left ordered (by norm_num)
  have lastOrdered : frozen.last ≤ actual.last :=
    mul_le_mul_of_nonneg_left ordered lastSlopePos.le
  have rightOrdered : frozen.right ≤ actual.right :=
    add_le_add_left lastOrdered 1
  have frozenFirstPos := frozen.positive.trans frozen.lower
  have frozenLastPos := frozenFirstPos.trans_le frozen.plateau
  have actualFirstPos := actual.positive.trans actual.lower
  have actualLastPos := actualFirstPos.trans_le actual.plateau
  have risingOrdered : frozen.first - frozen.left ≤ actual.first - actual.left := by
    change (65 / 192) * anchor - (31 / 96) * anchor ≤
      (65 / 192) * length - (31 / 96) * length
    linarith only [ordered]
  have plateauRatio : actual.last / actual.first = frozen.last / frozen.first := by
    change (lastSlope * length) / ((65 / 192) * length) =
      (lastSlope * anchor) / ((65 / 192) * anchor)
    field_simp [lengthPos.ne', anchorPos.ne']
  have risingRatio : (actual.first - actual.left) / (2 * actual.left) =
      (frozen.first - frozen.left) / (2 * frozen.left) := by
    change ((65 / 192) * length - (31 / 96) * length) / (2 * ((31 / 96) * length)) =
      ((65 / 192) * anchor - (31 / 96) * anchor) / (2 * ((31 / 96) * anchor))
    field_simp [lengthPos.ne', anchorPos.ne']
  have fall (size : ℝ) (positive : 0 < size) :
      (pilotPoissonWindow size upperBand positive).right -
      (pilotPoissonWindow size upperBand positive).last = 1 := by
    change lastSlope * size + 1 - lastSlope * size = 1
    ring
  have supportRatio : actual.right / actual.left ≤ frozen.right / frozen.left := by
    have rewrite (size : ℝ) (positive : 0 < size) :
        (pilotPoissonWindow size upperBand positive).right /
          (pilotPoissonWindow size upperBand positive).left =
          lastSlope / (31 / 96) + 1 / ((31 / 96) * size) := by
      change (lastSlope * size + 1) / ((31 / 96) * size) = _
      field_simp [positive.ne']
    rw [rewrite length lengthPos, rewrite anchor anchorPos]
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_one frozen.positive leftOrdered) _
  have area : longWindowAreaCap actual ≤ longWindowAreaCap frozen := by
    unfold longWindowAreaCap
    rw [plateauRatio, risingRatio, fall length lengthPos, fall anchor anchorPos]
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left lastOrdered (by norm_num))) _
  have first : 2 / actual.first ≤ 2 / frozen.first :=
    div_le_div_of_nonneg_left (by norm_num) frozenFirstPos firstOrdered
  have decay : r009FrozenPoissonDecay actual ≤ r009FrozenPoissonDecay frozen := by
    unfold r009FrozenPoissonDecay longWindowSecondDecayCap
    rw [fall length lengthPos, fall anchor anchorPos]
    have risingPositive := sub_pos.mpr frozen.lower
    have rising := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (mul_pos risingPositive frozen.positive)
      (mul_le_mul risingOrdered leftOrdered frozen.positive.le (sub_nonneg.mpr actual.lower.le))
    have middle := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (sq_pos_of_pos frozenFirstPos) (pow_le_pow_left₀ frozenFirstPos.le firstOrdered 2)
    have falling := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (mul_pos zero_lt_one frozenLastPos) (mul_le_mul_of_nonneg_left lastOrdered zero_le_one)
    have final := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (sq_pos_of_pos frozenLastPos) (pow_le_pow_left₀ frozenLastPos.le lastOrdered 2)
    exact add_le_add (add_le_add (add_le_add rising middle) falling) final
  have arch : longWindowAreaCap actual * exp (-actual.left / 2) / (1 - exp (-2 * actual.left)) ≤
      longWindowAreaCap frozen * exp (-frozen.left / 2) / (1 - exp (-2 * frozen.left)) := by
    have exponential : exp (-actual.left / 2) ≤ exp (-frozen.left / 2) := exp_le_exp.mpr (by linarith)
    have denominator : 0 < 1 - exp (-2 * frozen.left) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [frozen.positive]))
    have denominatorOrdered : 1 - exp (-2 * frozen.left) ≤ 1 - exp (-2 * actual.left) :=
      sub_le_sub_left (exp_le_exp.mpr (by linarith)) 1
    exact div_le_div₀ (by positivity [(pilotPoissonWindow_coefficients_nonneg frozen).1])
      (mul_le_mul area exponential (exp_pos _).le (pilotPoissonWindow_coefficients_nonneg frozen).1)
      denominator denominatorOrdered
  exact ⟨area, first, decay, add_le_add arch (primePowerFee_le_frozen leftOrdered rightOrdered supportRatio)⟩

/-- On the pilot, the actual transform is controlled by the hat at the left endpoint. -/
theorem pilotPoissonWindow_transform_le {anchor length : ℝ} (upperBand : Bool)
    (anchorPos : 0 < anchor) (ordered : anchor ≤ length) (height : ℝ) :
    let frozen := pilotPoissonWindow anchor upperBand anchorPos
    let actual := pilotPoissonWindow length upperBand (anchorPos.trans_le ordered)
    ‖actual.transform height‖ ≤ r009FrozenPoissonEnvelope frozen height := by
  obtain ⟨area, first, decay, _⟩ := pilotPoissonWindow_le_frozen upperBand anchorPos ordered
  apply (transform_le_longWindowTransformEnvelope _ height).trans
  apply (longWindowTransformEnvelope_le_r009FrozenPoissonEnvelope _ height).trans
  unfold r009FrozenPoissonEnvelope
  rw [poissonThreeBranchEnvelope_eq, poissonThreeBranchEnvelope_eq]
  by_cases zero : height = 0
  · simpa [zero] using area
  simp only [if_neg zero]
  exact min_le_min area (min_le_min (div_le_div_of_nonneg_right first (abs_nonneg _))
    (div_le_div_of_nonneg_right decay (sq_nonneg _)))

/-- The actual long column over a primitive character, with both analytic
inputs obtained from the same frozen Fourier envelope. -/
theorem pilotPoissonWindow_column_inputs [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {anchor length : ℝ} (upperBand : Bool)
    (anchorLower : 46.43 ≤ anchor) (ordered : anchor ≤ length)
    (cutoffPositive : 0 < N) (cutoff : length ≤ log (N : ℝ)) (height : ℝ) :
    let frozen := pilotPoissonWindow anchor upperBand (by linarith)
    let actual := pilotPoissonWindow length upperBand (by linarith)
    let slope := threeDecayPoissonSlope (longWindowAreaCap frozen) (2 / frozen.first)
      (r009FrozenPoissonDecay frozen) (5 / 4)
    ‖actual.primeColumn χ N height‖ ≤ pilotPoissonWindowRemainder frozen + slope / 5 +
        slope * (log f + log (4 + |height|)) ∧
      ENNReal.ofReal ‖actual.primeColumn χ N height‖ ≤
        ENNReal.ofReal (pilotPoissonWindowRemainder frozen) +
          dirichletZeroEnvelope conductor primitive (r009FrozenPoissonEnvelope frozen) height := by
  have anchorPos : 0 < anchor := by linarith
  have lengthLower := anchorLower.trans ordered
  let frozen := pilotPoissonWindow anchor upperBand anchorPos
  let actual := pilotPoissonWindow length upperBand (anchorPos.trans_le ordered)
  let slope := threeDecayPoissonSlope (longWindowAreaCap frozen) (2 / frozen.first)
    (r009FrozenPoissonDecay frozen) (5 / 4)
  have frozenLeftPos := frozen.positive
  have frozenFirstPos := frozenLeftPos.trans frozen.lower
  have frozenLastPos := frozenFirstPos.trans_le frozen.plateau
  have firstDecayPos : 0 < 2 / frozen.first := by positivity
  have secondDecayPos : 0 < r009FrozenPoissonDecay frozen := by
    have := sub_pos.mpr frozen.lower
    have := sub_pos.mpr frozen.upper
    unfold r009FrozenPoissonDecay longWindowSecondDecayCap
    positivity
  have areaPos := pilotPoissonWindow_area_pos frozen
  have slopeNonneg : 0 ≤ slope := by
    unfold slope threeDecayPoissonSlope
    positivity
  have leftLower : 8 ≤ actual.left := by
    change (8 : ℝ) ≤ (31 / 96) * length
    linarith only [lengthLower]
  have rightCutoff : actual.right ≤ log (N : ℝ) :=
    (pilotPoissonWindow_right_le_length upperBand lengthLower).trans cutoff
  let zeros := LZeros (LSeam_of conductor primitive)
  let actualTerm (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) *
    ‖actual.transform (ρ.val.im - height)‖
  let frozenTerm (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) *
    r009FrozenPoissonEnvelope frozen (height - ρ.val.im)
  let poissonTerm (ρ : zeros.carrier) := (zeros.mult ρ : ℝ) *
    ((5 / 4) / ((5 / 4) ^ 2 + (ρ.val.im - height) ^ 2))
  have term (ρ : zeros.carrier) : actualTerm ρ ≤ frozenTerm ρ := by
    unfold actualTerm frozenTerm
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have comparison := pilotPoissonWindow_transform_le upperBand anchorPos ordered (ρ.val.im - height)
    refine comparison.trans_eq ?_
    unfold r009FrozenPoissonEnvelope poissonThreeBranchEnvelope
    rw [← abs_neg (ρ.val.im - height), neg_sub]
  have termUpper (ρ : zeros.carrier) : frozenTerm ρ ≤ (2 * slope) * poissonTerm ρ := by
    unfold frozenTerm r009FrozenPoissonEnvelope
    rw [poissonThreeBranchEnvelope_eq]
    have bound := threeDecayEnvelope_le_poisson_fraction areaPos firstDecayPos secondDecayPos
      (by norm_num : (0 : ℝ) < 5 / 4) (height - ρ.val.im)
    apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans_eq
    unfold poissonTerm
    rw [show (height - ρ.val.im) ^ 2 = (ρ.val.im - height) ^ 2 by ring]
    ring
  have frozenNonneg (ρ : zeros.carrier) : 0 ≤ frozenTerm ρ := by
    unfold frozenTerm r009FrozenPoissonEnvelope
    exact mul_nonneg (Nat.cast_nonneg _) (poissonThreeBranchEnvelope_nonneg
      areaPos.le firstDecayPos.le secondDecayPos.le _)
  have poissonBound := poisson_height_bound χ conductor primitive
    (width := 5 / 4) le_rfl height
  have weightedSummable : Summable (fun ρ => (2 * slope) * poissonTerm ρ) :=
    poissonBound.1.mul_left _
  have frozenSummable : Summable frozenTerm :=
    Summable.of_nonneg_of_le frozenNonneg termUpper weightedSummable
  have actualSummable : Summable actualTerm :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      term frozenSummable
  have primeNorm := (actual.prime_difference χ N height).trans (actual.prime_power_fee N leftLower)
  rw [norm_sub_rev] at primeNorm
  have mangoldtNorm := mangoldt_bound_longWindowAreaCap actual χ conductor primitive
    height cutoffPositive rightCutoff
  have remainder := (pilotPoissonWindow_le_frozen upperBand anchorPos ordered).2.2.2
  have actual_bound : ‖actual.primeColumn χ N height‖ ≤
      pilotPoissonWindowRemainder frozen + ∑' ρ, frozenTerm ρ := by
    calc
      _ = ‖actual.mangoldtColumn χ N height +
          (actual.primeColumn χ N height - actual.mangoldtColumn χ N height)‖ := by
        congr 1
        ring
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add mangoldtNorm primeNorm).trans (by
        have comparison := actualSummable.tsum_le_tsum term frozenSummable
        change (∑' ρ, actualTerm ρ) +
            longWindowAreaCap actual * exp (-actual.left / 2) / (1 - exp (-2 * actual.left)) +
            actual.primePowerFee ≤ pilotPoissonWindowRemainder frozen + ∑' ρ, frozenTerm ρ
        calc
          _ = pilotPoissonWindowRemainder actual + ∑' ρ, actualTerm ρ := by
            unfold pilotPoissonWindowRemainder
            ring
          _ ≤ _ := add_le_add remainder comparison))
  constructor
  · have comparison := frozenSummable.tsum_le_tsum termUpper weightedSummable
    rw [tsum_mul_left] at comparison
    have poissonLog : 2 * (∑' ρ, poissonTerm ρ) ≤ log f + log (4 + |height|) + (1 / 5 : ℝ) := by
      norm_num [poissonTerm, max_def] at poissonBound ⊢
      exact poissonBound.2
    have scaled := mul_le_mul_of_nonneg_left poissonLog slopeNonneg
    linarith only [actual_bound, comparison, scaled]
  · refine ofReal_le_dirichlet_zeroColumn conductor primitive ?_
      (pilotPoissonWindow_coefficients_nonneg frozen).2 actual_bound
    unfold r009FrozenPoissonEnvelope
    exact poissonThreeBranchEnvelope_nonneg areaPos.le firstDecayPos.le secondDecayPos.le

/-- The two-width factorial estimate for the actual prime column across one pilot band. -/
theorem pilotPoissonWindow_factorialFourth [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {anchor length : ℝ} (upperBand : Bool)
    (anchorLower : 46.43 ≤ anchor) (ordered : anchor ≤ length)
    (cutoffPositive : 0 < N) (cutoff : length ≤ log (N : ℝ))
    {qCap hCap chargeCap massCap ell : ℝ}
    (qPos : 0 < qCap) (hNonneg : 0 ≤ hCap) (chargeNonneg : 0 ≤ chargeCap)
    (massNonneg : 0 ≤ massCap) (conductorUpper : log f ≤ ell)
    (caps :
      let frozen := pilotPoissonWindow anchor upperBand (by linarith)
      let slope := threeDecayPoissonSlope (longWindowAreaCap frozen) (2 / frozen.first)
        (r009FrozenPoissonDecay frozen) (5 / 4)
      let envelope := r009FrozenPoissonEnvelope frozen
      Integrable envelope ∧
      Integrable (fun y => envelope y * (0.2 + log (4 + |y|))) ∧
      slope ≤ qCap ∧ pilotPoissonWindowRemainder frozen + slope / 5 ≤ hCap ∧
      poissonEnvelopeCharge envelope 0 (pilotPoissonWindowRemainder frozen) ≤ chargeCap ∧
      poissonEnvelopeMass envelope ≤ massCap) :
    let actual := pilotPoissonWindow length upperBand (by linarith)
    Integrable (fun y => pilotPoissonFourthDensity y * ‖actual.primeColumn χ N y‖ ^ 4) ∧
      (∫ y : ℝ, pilotPoissonFourthDensity y * ‖actual.primeColumn χ N y‖ ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * qCap ^ 3 * pilotPoissonCubicBudget
          (hCap / qCap + log 4.72 + ell) (chargeCap + massCap * ell) massCap := by
  have anchorPos : 0 < anchor := by linarith
  let frozen := pilotPoissonWindow anchor upperBand anchorPos
  let actual := pilotPoissonWindow length upperBand (anchorPos.trans_le ordered)
  let envelope := r009FrozenPoissonEnvelope frozen
  let column (y : ℝ) := ‖actual.primeColumn χ N y‖
  have columnMeasurable : Measurable column := by
    unfold column Window.primeColumn ChenSections.LowerSwitchedProofMellin.critical
    fun_prop
  have fLogNonneg : 0 ≤ log (f : ℝ) := Real.log_nonneg (by exact_mod_cast conductor.le)
  have ellNonneg := fLogNonneg.trans conductorUpper
  obtain ⟨integrable, weighted, slopeUpper, interceptUpper, envelopeCharge, envelopeMass⟩ := caps
  have charge := poissonEnvelopeCharge_with_conductor integrable weighted ell
    (pilotPoissonWindowRemainder frozen)
  have chargeByConductor : poissonEnvelopeCharge envelope ell (pilotPoissonWindowRemainder frozen) ≤
      chargeCap + massCap * ell := by
    rw [charge.2]
    exact add_le_add envelopeCharge (mul_le_mul_of_nonneg_right envelopeMass ellNonneg)
  have envelopeMeasurable : Measurable envelope := poissonThreeBranchEnvelope_measurable _ _ _
  have envelopeNonneg (y : ℝ) : 0 ≤ envelope y :=
    (longWindowTransformEnvelope_nonneg frozen y).trans (longWindowTransformEnvelope_le_r009FrozenPoissonEnvelope frozen y)
  apply pilotPoissonFactorialFourth_le (by positivity) massNonneg hNonneg qPos ellNonneg
    columnMeasurable (fun _ => norm_nonneg _)
  · intro y
    have original := (pilotPoissonWindow_column_inputs χ conductor primitive upperBand anchorLower
      ordered cutoffPositive cutoff y).1
    have heightLogNonneg : 0 ≤ log (4 + |y|) :=
      Real.log_nonneg (by linarith only [abs_nonneg y])
    have combined := add_le_add interceptUpper
      (mul_le_mul_of_nonneg_right slopeUpper (add_nonneg fLogNonneg heightLogNonneg))
    exact original.trans (combined.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add_left conductorUpper _) qPos.le)))
  · intro base member width widthOrdered
    have rootLower : (5 : ℝ) / 4 ≤ sqrt 3 := by
      exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have rootUpper : sqrt (3 : ℝ) ≤ 5 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have baseBounds : 5 / 4 ≤ base ∧ base ≤ 5 / 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member
      rcases member with rfl | rfl
      · exact ⟨rootLower, rootUpper⟩
      · norm_num
    have widthPositive : 0 < width := by linarith [baseBounds.1]
    have widthsNonneg : 0 ≤ log (width / base) := Real.log_nonneg
      ((one_le_div (by linarith [baseBounds.1] : 0 < base)).2 widthOrdered)
    have canonical (y : ℝ) : pilotPoissonNormalized width y = poissonDensityENN width y := by
      unfold pilotPoissonNormalized pilotPoissonDenominator
        poissonDensityENN normalizedPoissonDensity
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      field_simp [Real.pi_ne_zero, widthPositive.ne',
        show y ^ 2 + width ^ 2 ≠ 0 by positivity]
    simp_rw [canonical]
    refine (dirichlet_poisson_column_width_le χ conductor primitive baseBounds.1 baseBounds.2
      widthOrdered envelopeMeasurable envelopeNonneg integrable charge.1 conductorUpper
      (pilotPoissonWindow_coefficients_nonneg frozen).2 chargeByConductor (fun y => ?_)).trans ?_
    · exact (pilotPoissonWindow_column_inputs χ conductor primitive upperBand anchorLower
        ordered cutoffPositive cutoff y).2
    · exact ENNReal.ofReal_le_ofReal
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right envelopeMass widthsNonneg))

/-- A fallback estimate for each conductor using the exponential fourth-moment
budget. The same two windows and the same spectral column are used. -/
theorem pilotPoissonWindow_chernoffFourth [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {anchor length : ℝ} (upperBand : Bool)
    (anchorLower : 46.43 ≤ anchor) (ordered : anchor ≤ length)
    (cutoffPositive : 0 < N) (cutoff : length ≤ log (N : ℝ))
    {k qCap hCap chargeCap massCap : ℝ}
    (kPos : 0 < k) (kSmall : 3 * k < 1) (qPos : 0 < qCap) (massPos : 0 < massCap)
    (caps :
      let frozen := pilotPoissonWindow anchor upperBand (by linarith)
      let slope := threeDecayPoissonSlope (longWindowAreaCap frozen) (2 / frozen.first)
        (r009FrozenPoissonDecay frozen) (5 / 4)
      let envelope := r009FrozenPoissonEnvelope frozen
      Integrable envelope ∧
      Integrable (fun y => envelope y * (0.2 + log (4 + |y|))) ∧
      slope ≤ qCap ∧ pilotPoissonWindowRemainder frozen + slope / 5 ≤ hCap ∧
      poissonEnvelopeCharge envelope 0 (pilotPoissonWindowRemainder frozen) ≤ chargeCap ∧
      poissonEnvelopeMass envelope ≤ massCap) :
    let actual := pilotPoissonWindow length upperBand (by linarith)
    Integrable (fun y => r009PoissonMellinDensity 0 y * ‖actual.primeColumn χ N y‖ ^ 4) ∧
      (∫ y : ℝ, r009PoissonMellinDensity 0 y * ‖actual.primeColumn χ N y‖ ^ 4) ≤
        r009PoissonFourthPowerBound k f qCap hCap chargeCap massCap := by
  have anchorPos : 0 < anchor := by linarith
  let frozen := pilotPoissonWindow anchor upperBand anchorPos
  let actual := pilotPoissonWindow length upperBand (anchorPos.trans_le ordered)
  let envelope := r009FrozenPoissonEnvelope frozen
  let column (y : ℝ) := ‖actual.primeColumn χ N y‖
  have columnMeasurable : Measurable column := by
    unfold column Window.primeColumn ChenSections.LowerSwitchedProofMellin.critical
    fun_prop
  have fLogNonneg : 0 ≤ log (f : ℝ) := Real.log_nonneg (by exact_mod_cast conductor.le)
  obtain ⟨integrable, weighted, slopeUpper, interceptUpper, envelopeCharge, envelopeMass⟩ := caps
  have envelopeMeasurable : Measurable envelope := poissonThreeBranchEnvelope_measurable _ _ _
  have envelopeNonneg (y : ℝ) : 0 ≤ envelope y :=
    (longWindowTransformEnvelope_nonneg frozen y).trans (longWindowTransformEnvelope_le_r009FrozenPoissonEnvelope frozen y)
  apply pilotPoissonFourth_le χ conductor primitive kPos kSmall qPos
    envelopeMeasurable envelopeNonneg integrable weighted (pilotPoissonWindow_coefficients_nonneg frozen).2
    massPos envelopeCharge envelopeMass columnMeasurable (fun _ => norm_nonneg _)
  · intro y
    have original := (pilotPoissonWindow_column_inputs χ conductor primitive upperBand anchorLower
      ordered cutoffPositive cutoff y).1
    exact original.trans (add_le_add interceptUpper
      (mul_le_mul_of_nonneg_right slopeUpper
        (add_nonneg fLogNonneg (Real.log_nonneg (by linarith [abs_nonneg y])))))
  · intro y
    exact (pilotPoissonWindow_column_inputs χ conductor primitive upperBand anchorLower
      ordered cutoffPositive cutoff y).2

/-- The new exact moment estimate and the old exponential estimate use the
same two-width density at Mellin exponent zero. -/
theorem pilotPoissonFourthDensity_eq_r009 (y : ℝ) :
    pilotPoissonFourthDensity y = r009PoissonMellinDensity 0 y := by
  simp [pilotPoissonFourthDensity, pilotPoissonDenominator, r009PoissonMellinDensity, poissonMellinDensity]

#print axioms pilotPoissonWindow_le_frozen
#print axioms pilotPoissonWindow_column_inputs
#print axioms pilotPoissonWindow_factorialFourth
#print axioms pilotPoissonWindow_chernoffFourth

end

end UnifiedSievePilot
