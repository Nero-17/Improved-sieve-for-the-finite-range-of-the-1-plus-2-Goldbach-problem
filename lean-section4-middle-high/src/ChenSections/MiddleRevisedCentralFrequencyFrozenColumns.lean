import ChenSections.MiddleRevisedCentralFrequencyColumnBounds
import ChenSections.MiddleRevisedCentralSelbergPhysical

namespace ChenSections.MiddleRevised

open Real Section4Spectrum Zeta23 Zeta23.ThmE

noncomputable section

local instance {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

def commonFrequencyFrozenShortCharge (anchor : ℝ) (anchorLower : 90 ≤ anchor) : ℝ :=
  let window := centralMWindow anchor anchorLower
  commonFrequencyTrivialZeroFee (longWindowAreaCap window) window.left + window.primePowerFee +
    commonFrequencyDeletedPrimeFee window.left anchor

def commonFrequencyFrozenLongCharge (anchor : ℝ) (anchorLower : 90 ≤ anchor) : ℝ :=
  commonFrequencyTrivialZeroFee (commonFrequencyFrozenLongArea anchor) ((31 / 96) * anchor) +
    (centralHWindow anchor anchorLower).primePowerFee + commonFrequencyDeletedPrimeFee ((31 / 96) * anchor) anchor

def commonFrequencyFrozenLongSlope (anchor : ℝ) : ℝ :=
  threeDecayPoissonSlope (commonFrequencyFrozenLongArea anchor) (commonFrequencyFrozenLongLinear anchor)
    (commonFrequencyFrozenLongQuadratic anchor) (7 / 10)

theorem commonFrequency_frozenLongSlope_nonneg {anchor : ℝ} (anchorLower : 90 ≤ anchor) :
    0 ≤ commonFrequencyFrozenLongSlope anchor := by
  obtain ⟨area, _, _⟩ := commonFrequency_frozenLong_parameters anchorLower
  unfold commonFrequencyFrozenLongSlope threeDecayPoissonSlope
  exact div_nonneg ((by positivity : 0 ≤ commonFrequencyFrozenLongArea anchor * (7 / 10) ^ 2 +
    commonFrequencyFrozenLongLinear anchor ^ 2 / commonFrequencyFrozenLongArea anchor).trans (le_max_left _ _))
    (by norm_num)

theorem commonFrequency_log_physicalModulus_le {modulus : ℕ} {length : ℝ}
    (lengthLower : 90 ≤ length) (positive : 0 < modulus)
    (physical : (modulus : ℝ) ≤ 105 * upperSwitchSelbergLevel length ^ 2) :
    log (modulus : ℝ) ≤ 2 * length + log 105 := by
  refine (log_le_log (Nat.cast_pos.mpr positive) physical).trans ?_
  have levelPositive : 0 < upperSwitchSelbergLevel length := exp_pos _
  rw [log_mul (by norm_num : (105 : ℝ) ≠ 0) (pow_ne_zero _ levelPositive.ne'), log_pow,
    upperSwitchSelbergLevel, log_exp]
  norm_num
  linarith

/-- The physical short column is dominated by the frozen short zero envelope. -/
theorem commonFrequency_short_columnEnvelope_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    {anchor Cstar : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (frozenCharge : commonFrequencyFrozenShortCharge anchor anchorLower ≤ Cstar) (height : ℝ) :
    ENNReal.ofReal ‖commonFrequencyPrunedPrimeColumn (commonFrequencyShortWindow (anchorLower.trans ordered))
      χ N excluded height‖ ≤ ENNReal.ofReal Cstar + dirichletZeroEnvelope conductor χ.primitiveCharacter_isPrimitive
        (longWindowTransformEnvelope (centralMWindow anchor anchorLower)) height := by
  let length := log (N : ℝ)
  let actual := commonFrequencyShortWindow (anchorLower.trans ordered)
  let frozen := centralMWindow anchor anchorLower
  have leftOrdered : frozen.left ≤ actual.left := by unfold frozen actual centralMWindow commonFrequencyShortWindow; linarith
  have areaUpper : longWindowAreaCap actual ≤ longWindowAreaCap frozen := by
    simpa only [actual, frozen, longWindowTransformEnvelope, ite_true] using
      commonFrequency_shortEnvelope_le_frozen anchorLower ordered 0
  have trivialBound := commonFrequency_trivialZeroFee_le_frozen frozen.positive leftOrdered
    (commonFrequency_longWindowAreaCap_nonneg actual) areaUpper
  have powers : actual.primePowerFee ≤ frozen.primePowerFee := by
    unfold actual frozen
    rw [commonFrequencyShortWindow_eq_centralM]
    exact centralM_primePowerFee_le_anchor anchorLower ordered
  have deletionBound : (exp (-actual.left / 2) / actual.left) * log ((q * excluded : ℕ) : ℝ) ≤
      commonFrequencyDeletedPrimeFee frozen.left anchor := by
    refine (mul_le_mul_of_nonneg_left modulusUpper (div_nonneg (exp_pos _).le actual.positive.le)).trans ?_
    exact commonFrequency_deletedPrimeFee_le_frozen (by linarith : 0 ≤ anchor) ordered
      (by norm_num : (0 : ℝ) < 3 / 32) (by norm_num : (0 : ℝ) ≤ 1 / 80) frozen.positive
  have cutoff : actual.right ≤ length := by
    unfold actual commonFrequencyShortWindow length
    linarith only [anchorLower.trans ordered]
  have leftLower : 8 ≤ actual.left := by
    unfold actual commonFrequencyShortWindow
    linarith only [anchorLower.trans ordered]
  have chargeUpper := (add_le_add (add_le_add trivialBound powers) deletionBound).trans frozenCharge
  exact commonFrequency_prunedPrimeColumn_zeroEnvelope_le actual χ conductor NPositive excludedPositive leftLower cutoff
    chargeUpper (commonFrequency_shortEnvelope_le_frozen anchorLower ordered) (longWindowTransformEnvelope_even frozen) height

/-- The physical long column inherits the rounded envelope at the frozen length. -/
theorem commonFrequency_long_columnEnvelope_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    {anchor Cstar : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (frozenCharge : commonFrequencyFrozenLongCharge anchor anchorLower ≤ Cstar) (height : ℝ) :
    ENNReal.ofReal ‖commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow (anchorLower.trans ordered))
      χ N excluded height‖ ≤ ENNReal.ofReal Cstar + dirichletZeroEnvelope conductor χ.primitiveCharacter_isPrimitive
        (commonFrequencyFrozenLongEnvelope anchor) height := by
  let length := log (N : ℝ)
  let actual := commonFrequencyLongWindow (anchorLower.trans ordered)
  let frozen := centralHWindow anchor anchorLower
  have leftOrdered : frozen.left ≤ actual.left := by unfold frozen actual centralHWindow commonFrequencyLongWindow; linarith
  have areaUpper : longWindowAreaCap actual ≤ commonFrequencyFrozenLongArea anchor := by
    unfold actual
    rw [commonFrequencyLongWindow_eq_centralH]
    exact (commonFrequency_longCaps_le_frozen anchorLower ordered).1
  have trivialBound := commonFrequency_trivialZeroFee_le_frozen frozen.positive leftOrdered
    (commonFrequency_longWindowAreaCap_nonneg actual) areaUpper
  have powers : actual.primePowerFee ≤ frozen.primePowerFee := by
    unfold actual frozen
    rw [commonFrequencyLongWindow_eq_centralH]
    exact centralH_primePowerFee_le_anchor anchorLower ordered
  have deletionBound : (exp (-actual.left / 2) / actual.left) * log ((q * excluded : ℕ) : ℝ) ≤
      commonFrequencyDeletedPrimeFee frozen.left anchor := by
    refine (mul_le_mul_of_nonneg_left modulusUpper (div_nonneg (exp_pos _).le actual.positive.le)).trans ?_
    have compare := commonFrequency_deletedPrimeFee_le_frozen (by linarith : 0 ≤ anchor) ordered
      (by norm_num : (0 : ℝ) < 31 / 96) (by norm_num : (0 : ℝ) ≤ 0)
      (by simpa only [frozen, centralHWindow, sub_zero] using frozen.positive : (0 : ℝ) < (31 / 96) * anchor - 0)
    simpa only [actual, frozen, commonFrequencyLongWindow, centralHWindow, sub_zero, commonFrequencyDeletedPrimeFee]
      using compare
  have cutoff : actual.right ≤ length := by
    unfold actual commonFrequencyLongWindow length
    linarith only [anchorLower.trans ordered]
  have leftLower : 8 ≤ actual.left := by
    unfold actual commonFrequencyLongWindow
    linarith only [anchorLower.trans ordered]
  have chargeUpper := (add_le_add (add_le_add trivialBound powers) deletionBound).trans frozenCharge
  exact commonFrequency_prunedPrimeColumn_zeroEnvelope_le actual χ conductor NPositive excludedPositive leftLower cutoff
    chargeUpper (commonFrequency_longEnvelope_le_frozen anchorLower ordered) (by
      intro x
      simp [commonFrequencyFrozenLongEnvelope, poissonThreeBranchEnvelope]) height

theorem commonFrequency_frozenLongEnvelope_le_poisson {anchor : ℝ} (anchorLower : 90 ≤ anchor) (height : ℝ) :
    commonFrequencyFrozenLongEnvelope anchor height ≤
      2 * commonFrequencyFrozenLongSlope anchor * Section4Spectrum.poissonKernel (7 / 10) height := by
  obtain ⟨area, linear, quadratic⟩ := commonFrequency_frozenLong_parameters anchorLower
  unfold commonFrequencyFrozenLongEnvelope commonFrequencyFrozenLongSlope
  rw [poissonThreeBranchEnvelope_eq]
  exact threeDecayEnvelope_le_sharp_poisson area linear quadratic (by norm_num) height

theorem commonFrequency_frozenLongZeroSum_le [GeneralizedRiemannHypothesis]
    {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {anchor : ℝ} (anchorLower : 90 ≤ anchor) (height : ℝ) :
    dirichletZeroEnvelope conductor primitive (commonFrequencyFrozenLongEnvelope anchor) height ≤
      ENNReal.ofReal (commonFrequencyFrozenLongSlope anchor * (log f + log (4 + |height|) + 7.322)) := by
  let slope := commonFrequencyFrozenLongSlope anchor
  let zeros := LZeros (LSeam_of conductor primitive)
  let term (ρ : zeros.carrier) := (2 * slope) * ((zeros.mult ρ : ℝ) *
    Section4Spectrum.poissonKernel (7 / 10) (ρ.val.im - height))
  have slopeNonnegative : 0 ≤ slope := commonFrequency_frozenLongSlope_nonneg anchorLower
  have poisson := central_poisson_seven_tenths χ conductor primitive height
  have termNonnegative (ρ : zeros.carrier) : 0 ≤ term ρ := by unfold term Section4Spectrum.poissonKernel; positivity
  calc
    _ ≤ ∑' ρ : zeros.carrier, ENNReal.ofReal (term ρ) := by
      unfold dirichletZeroEnvelope
      apply ENNReal.tsum_le_tsum
      intro ρ
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have compare := commonFrequency_frozenLongEnvelope_le_poisson anchorLower (height - ρ.val.im)
      rw [show Section4Spectrum.poissonKernel (7 / 10) (height - ρ.val.im) =
          Section4Spectrum.poissonKernel (7 / 10) (ρ.val.im - height) by
        unfold Section4Spectrum.poissonKernel
        rw [← neg_sub (ρ.val.im) height, neg_sq]] at compare
      exact (mul_le_mul_of_nonneg_left compare (Nat.cast_nonneg _)).trans_eq (by unfold term slope; ring)
    _ = ENNReal.ofReal (∑' ρ : zeros.carrier, term ρ) :=
      (ENNReal.ofReal_tsum_of_nonneg termNonnegative (poisson.1.mul_left (2 * slope))).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold term
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left poisson.2 (by positivity)).trans_eq (by unfold slope; ring)

/-- The actual long prime column has the affine conductor-logarithm bound. -/
theorem commonFrequency_long_column_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    {anchor Cstar : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (chargeNonnegative : 0 ≤ Cstar) (frozenCharge : commonFrequencyFrozenLongCharge anchor anchorLower ≤ Cstar)
    (height : ℝ) :
    ‖commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow (anchorLower.trans ordered)) χ N excluded height‖ ≤
      (Cstar + commonFrequencyFrozenLongSlope anchor * 7.322) +
        commonFrequencyFrozenLongSlope anchor * (log (χ.conductor : ℝ) + log (4 + |height|)) := by
  have zeta := commonFrequency_frozenLongZeroSum_le χ.primitiveCharacter conductor
    χ.primitiveCharacter_isPrimitive anchorLower height
  have envelope := (commonFrequency_long_columnEnvelope_le χ conductor NPositive excludedPositive anchorLower ordered
    modulusUpper frozenCharge height).trans (add_le_add le_rfl zeta)
  have logNonnegative : 0 ≤ log (χ.conductor : ℝ) := log_nonneg (by exact_mod_cast conductor.le)
  have heightLogNonnegative : 0 ≤ log (4 + |height|) := log_nonneg (by linarith [abs_nonneg height])
  have slopeNonnegative := commonFrequency_frozenLongSlope_nonneg anchorLower
  have spectralNonnegative : 0 ≤ commonFrequencyFrozenLongSlope anchor *
      (log (χ.conductor : ℝ) + log (4 + |height|) + 7.322) := by positivity
  rw [← ENNReal.ofReal_add chargeNonnegative spectralNonnegative] at envelope
  have realBound := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr envelope
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (add_nonneg chargeNonnegative spectralNonnegative)] at realBound
  exact realBound.trans_eq (by ring)

#print axioms commonFrequency_short_columnEnvelope_le
#print axioms commonFrequency_long_column_le

end

end ChenSections.MiddleRevised
