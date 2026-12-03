import ChenSections.MiddleRevisedCentralFrequencyFrozenColumns

namespace ChenSections.MiddleRevised

open Real Section4Spectrum Zeta23 Zeta23.ThmE

noncomputable section

def commonFrequencyFrozenUpperLeft (anchor : ℝ) : ℝ := (29 / 64) * anchor

def commonFrequencyFrozenUpperArea (anchor : ℝ) : ℝ :=
  log (((7 / 12) * anchor + 1 / 80) / commonFrequencyFrozenUpperLeft anchor) +
    (1 / 5) / (2 * commonFrequencyFrozenUpperLeft anchor) + (1 / 64) / (2 * (7 / 12))

def commonFrequencyFrozenUpperLinear (anchor : ℝ) : ℝ := 2 / commonFrequencyFrozenUpperLeft anchor

def commonFrequencyFrozenUpperQuadratic (anchor : ℝ) : ℝ :=
  2 / ((1 / 5) * commonFrequencyFrozenUpperLeft anchor) + 2 / (commonFrequencyFrozenUpperLeft anchor ^ 2) +
    2 / ((anchor / 64) * ((7 / 12) * anchor))

def commonFrequencyFrozenUpperEnvelope (anchor : ℝ) : ℝ → ℝ :=
  poissonThreeBranchEnvelope (commonFrequencyFrozenUpperArea anchor)
    (commonFrequencyFrozenUpperLinear anchor) (commonFrequencyFrozenUpperQuadratic anchor)

theorem commonFrequency_frozenUpper_parameters {anchor : ℝ} (anchorLower : 90 ≤ anchor) :
    0 < commonFrequencyFrozenUpperArea anchor ∧ 0 < commonFrequencyFrozenUpperLinear anchor ∧
      0 < commonFrequencyFrozenUpperQuadratic anchor := by
  have positive : 0 < anchor := by linarith
  unfold commonFrequencyFrozenUpperArea commonFrequencyFrozenUpperLinear commonFrequencyFrozenUpperQuadratic commonFrequencyFrozenUpperLeft
  have ratio : 1 ≤ ((7 / 12) * anchor + 1 / 80) / ((29 / 64) * anchor) :=
    (one_le_div (by positivity)).mpr (by linarith)
  have risingNonneg : 0 ≤ (1 / 5 : ℝ) / (2 * (29 / 64 * anchor)) := by positivity
  exact ⟨by linarith only [log_nonneg ratio, risingNonneg], by positivity, by positivity⟩

theorem commonFrequency_upperCaps_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (lengthOrdered : anchor ≤ length) :
    let window := centralKWindow length (anchorLower.trans lengthOrdered)
    longWindowAreaCap window ≤ commonFrequencyFrozenUpperArea anchor ∧
      2 / window.first ≤ commonFrequencyFrozenUpperLinear anchor ∧
      longWindowSecondDecayCap window ≤ commonFrequencyFrozenUpperQuadratic anchor := by
  let window := centralKWindow length (anchorLower.trans lengthOrdered)
  have anchorPositive : 0 < anchor := by linarith
  have lengthPositive : 0 < length := anchorPositive.trans_le lengthOrdered
  have frozenPositive : 0 < commonFrequencyFrozenUpperLeft anchor := by unfold commonFrequencyFrozenUpperLeft; positivity
  have frozenLeft : commonFrequencyFrozenUpperLeft anchor ≤ window.left := by
    unfold commonFrequencyFrozenUpperLeft window centralKWindow
    linarith only [lengthOrdered]
  have frozenFirst := frozenLeft.trans window.lower.le
  have lowerWidth : window.first - window.left = 1 / 5 := by unfold window centralKWindow; ring
  have upperWidth : window.right - window.last = length / 64 := by unfold window centralKWindow; ring
  have ratio (x : ℝ) (positive : 0 < x) :
      ((7 / 12) * x + 1 / 80) / ((29 / 64) * x) =
        (7 / 12) / (29 / 64) + (1 / 80) / ((29 / 64) * x) := by field_simp [positive.ne']
  have plateau : log (window.last / window.first) ≤
      log (((7 / 12) * anchor + 1 / 80) / commonFrequencyFrozenUpperLeft anchor) := by
    have ratioPos : 0 < window.last / window.first := div_pos ((window.positive.trans window.lower).trans_le window.plateau)
      (window.positive.trans window.lower)
    apply log_le_log ratioPos
    have larger : (29 / 64 : ℝ) * length ≤ window.first := by unfold window centralKWindow; linarith
    calc
      _ ≤ window.last / ((29 / 64) * length) :=
        div_le_div_of_nonneg_left (by unfold window centralKWindow; positivity) (by positivity) larger
      _ ≤ _ := by
        change ((7 / 12) * length + 1 / 80) / ((29 / 64) * length) ≤
          ((7 / 12) * anchor + 1 / 80) / ((29 / 64) * anchor)
        rw [ratio length lengthPositive, ratio anchor anchorPositive]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have rising : (window.first - window.left) / (2 * window.left) ≤ (1 / 5) / (2 * commonFrequencyFrozenUpperLeft anchor) := by
    rw [lowerWidth]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left frozenLeft (by norm_num))
  have falling : (window.right - window.last) / (2 * window.last) ≤ (1 / 64) / (2 * (7 / 12)) := by
    rw [upperWidth]
    change (length / 64) / (2 * ((7 / 12) * length + 1 / 80)) ≤ _
    calc
      _ ≤ (length / 64) / (2 * ((7 / 12) * length)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp [lengthPositive.ne']
  refine ⟨?_, ?_, ?_⟩
  · unfold longWindowAreaCap commonFrequencyFrozenUpperArea
    linarith only [plateau, rising, falling]
  · exact div_le_div_of_nonneg_left (by norm_num) frozenPositive frozenFirst
  · unfold longWindowSecondDecayCap commonFrequencyFrozenUpperQuadratic
    rw [lowerWidth, upperWidth]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left frozenLeft (by norm_num))
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ frozenPositive.le frozenFirst 2)
    · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul (by linarith only [lengthOrdered]) (by
        change (7 / 12) * anchor ≤ (7 / 12) * length + 1 / 80
        linarith only [lengthOrdered])
        (by positivity) (by positivity)

theorem commonFrequency_upperEnvelope_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (lengthOrdered : anchor ≤ length) (height : ℝ) :
    longWindowTransformEnvelope (commonFrequencyUpperWindow (anchorLower.trans lengthOrdered)) height ≤
      commonFrequencyFrozenUpperEnvelope anchor height := by
  rw [commonFrequencyUpperWindow_eq_centralK, commonFrequencyFrozenUpperEnvelope, poissonThreeBranchEnvelope_eq]
  obtain ⟨area, linear, quadratic⟩ := commonFrequency_upperCaps_le_frozen anchorLower lengthOrdered
  by_cases zero : height = 0
  · simpa only [longWindowTransformEnvelope, ite_eq_left zero] using area
  · simp only [longWindowTransformEnvelope, ite_eq_right zero]
    exact min_le_min area (min_le_min (div_le_div_of_nonneg_right linear (abs_nonneg _))
      (div_le_div_of_nonneg_right quadratic (sq_nonneg _)))

local instance {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

def commonFrequencyFrozenUpperCharge (anchor : ℝ) (anchorLower : 90 ≤ anchor) : ℝ :=
  commonFrequencyTrivialZeroFee (commonFrequencyFrozenUpperArea anchor) (commonFrequencyFrozenUpperLeft anchor) +
    (centralKWindow anchor anchorLower).primePowerFee + commonFrequencyDeletedPrimeFee (commonFrequencyFrozenUpperLeft anchor) anchor

def commonFrequencyFrozenUpperSlope (anchor : ℝ) : ℝ :=
  threeDecayPoissonSlope (commonFrequencyFrozenUpperArea anchor) (commonFrequencyFrozenUpperLinear anchor)
    (commonFrequencyFrozenUpperQuadratic anchor) 1

theorem commonFrequency_frozenUpperSlope_nonneg {anchor : ℝ} (anchorLower : 90 ≤ anchor) :
    0 ≤ commonFrequencyFrozenUpperSlope anchor := by
  obtain ⟨area, _, _⟩ := commonFrequency_frozenUpper_parameters anchorLower
  unfold commonFrequencyFrozenUpperSlope threeDecayPoissonSlope
  exact div_nonneg ((by positivity : 0 ≤ commonFrequencyFrozenUpperArea anchor * 1 ^ 2 +
    commonFrequencyFrozenUpperLinear anchor ^ 2 / commonFrequencyFrozenUpperArea anchor).trans (le_max_left _ _))
    (by norm_num)

theorem commonFrequency_upper_columnEnvelope_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    {anchor Cstar : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (frozenCharge : commonFrequencyFrozenUpperCharge anchor anchorLower ≤ Cstar) (height : ℝ) :
    ENNReal.ofReal ‖commonFrequencyPrunedPrimeColumn (commonFrequencyUpperWindow (anchorLower.trans ordered))
      χ N excluded height‖ ≤ ENNReal.ofReal Cstar + dirichletZeroEnvelope conductor χ.primitiveCharacter_isPrimitive
        (commonFrequencyFrozenUpperEnvelope anchor) height := by
  let length := log (N : ℝ)
  let actual := commonFrequencyUpperWindow (anchorLower.trans ordered)
  let frozen := commonFrequencyFrozenUpperLeft anchor
  let rounded := commonFrequencyFrozenUpperLeft length
  have frozenPos : 0 < frozen := by unfold frozen commonFrequencyFrozenUpperLeft; linarith
  have roundedPos : 0 < rounded := by unfold rounded commonFrequencyFrozenUpperLeft; linarith only [anchorLower.trans ordered]
  have roundedLe : rounded ≤ actual.left := by unfold rounded actual commonFrequencyFrozenUpperLeft commonFrequencyUpperWindow; linarith
  have leftLe : frozen ≤ actual.left := (show frozen ≤ rounded by unfold frozen rounded commonFrequencyFrozenUpperLeft; linarith).trans roundedLe
  have areaUpper : longWindowAreaCap actual ≤ commonFrequencyFrozenUpperArea anchor := by
    unfold actual
    rw [commonFrequencyUpperWindow_eq_centralK]
    exact (commonFrequency_upperCaps_le_frozen anchorLower ordered).1
  have trivial := commonFrequency_trivialZeroFee_le_frozen frozenPos leftLe
    (commonFrequency_longWindowAreaCap_nonneg actual) areaUpper
  have powers : actual.primePowerFee ≤ (centralKWindow anchor anchorLower).primePowerFee := by
    unfold actual
    rw [commonFrequencyUpperWindow_eq_centralK]
    exact centralK_primePowerFee_le_anchor anchorLower ordered
  have deletion : (exp (-actual.left / 2) / actual.left) * log ((q * excluded : ℕ) : ℝ) ≤
      commonFrequencyDeletedPrimeFee frozen anchor := by
    have multiplier : exp (-actual.left / 2) / actual.left ≤ exp (-rounded / 2) / rounded := by
      calc
        _ ≤ exp (-rounded / 2) / actual.left :=
          div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [roundedLe])) actual.positive.le
        _ ≤ _ := div_le_div_of_nonneg_left (exp_pos _).le roundedPos roundedLe
    have logNonneg : 0 ≤ 2 * length + log 105 := by
      linarith only [anchorLower.trans ordered, log_nonneg (by norm_num : (1 : ℝ) ≤ 105)]
    have frozenLe := commonFrequency_deletedPrimeFee_le_frozen (by linarith : 0 ≤ anchor) ordered
      (by norm_num : (0 : ℝ) < 29 / 64) (by norm_num : (0 : ℝ) ≤ 0)
      (by unfold frozen commonFrequencyFrozenUpperLeft at frozenPos; simpa only [sub_zero] using frozenPos)
    calc
      _ ≤ (exp (-actual.left / 2) / actual.left) * (2 * length + log 105) :=
        mul_le_mul_of_nonneg_left modulusUpper (div_nonneg (exp_pos _).le actual.positive.le)
      _ ≤ commonFrequencyDeletedPrimeFee rounded length := mul_le_mul_of_nonneg_right multiplier logNonneg
      _ ≤ _ := by simpa only [rounded, frozen, commonFrequencyFrozenUpperLeft, length, sub_zero] using frozenLe
  have cutoff : actual.right ≤ length := by
    unfold actual
    rw [commonFrequencyUpperWindow_eq_centralK]
    change (115 / 192) * length + 1 / 80 ≤ length
    have lengthLower : 90 ≤ length := anchorLower.trans ordered
    linarith only [lengthLower]
  have leftLower : 8 ≤ actual.left := by unfold actual commonFrequencyUpperWindow; linarith only [anchorLower.trans ordered]
  have chargeUpper := (add_le_add (add_le_add trivial powers) deletion).trans frozenCharge
  exact commonFrequency_prunedPrimeColumn_zeroEnvelope_le actual χ conductor NPositive excludedPositive leftLower cutoff
    chargeUpper (commonFrequency_upperEnvelope_le_frozen anchorLower ordered) (by
      intro x
      simp [commonFrequencyFrozenUpperEnvelope, poissonThreeBranchEnvelope]) height

theorem commonFrequency_frozenUpperEnvelope_le_poisson {anchor : ℝ} (anchorLower : 90 ≤ anchor) (height : ℝ) :
    commonFrequencyFrozenUpperEnvelope anchor height ≤
      2 * commonFrequencyFrozenUpperSlope anchor * Section4Spectrum.poissonKernel 1 height := by
  obtain ⟨area, linear, quadratic⟩ := commonFrequency_frozenUpper_parameters anchorLower
  unfold commonFrequencyFrozenUpperEnvelope commonFrequencyFrozenUpperSlope
  rw [poissonThreeBranchEnvelope_eq]
  exact threeDecayEnvelope_le_sharp_poisson area linear quadratic zero_lt_one height

theorem commonFrequency_frozenUpperZeroSum_le [GeneralizedRiemannHypothesis]
    {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {anchor : ℝ} (anchorLower : 90 ≤ anchor) (height : ℝ) :
    dirichletZeroEnvelope conductor primitive (commonFrequencyFrozenUpperEnvelope anchor) height ≤
      ENNReal.ofReal (commonFrequencyFrozenUpperSlope anchor * (log f + log (4 + |height|) + 1.326)) := by
  let slope := commonFrequencyFrozenUpperSlope anchor
  let zeros := LZeros (LSeam_of conductor primitive)
  let term (ρ : zeros.carrier) := (2 * slope) * ((zeros.mult ρ : ℝ) *
    Section4Spectrum.poissonKernel 1 (ρ.val.im - height))
  have slopeNonnegative : 0 ≤ slope := commonFrequency_frozenUpperSlope_nonneg anchorLower
  have poisson := central_poisson_one χ conductor primitive height
  have termNonnegative (ρ : zeros.carrier) : 0 ≤ term ρ := by unfold term Section4Spectrum.poissonKernel; positivity
  calc
    _ ≤ ∑' ρ : zeros.carrier, ENNReal.ofReal (term ρ) := by
      unfold dirichletZeroEnvelope
      apply ENNReal.tsum_le_tsum
      intro ρ
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have compare := commonFrequency_frozenUpperEnvelope_le_poisson anchorLower (height - ρ.val.im)
      rw [show Section4Spectrum.poissonKernel 1 (height - ρ.val.im) =
          Section4Spectrum.poissonKernel 1 (ρ.val.im - height) by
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

/-- The actual K column with its rounded frozen charge and width-one Poisson estimate. -/
theorem commonFrequency_upper_column_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    {anchor Cstar : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (chargeNonnegative : 0 ≤ Cstar) (frozenCharge : commonFrequencyFrozenUpperCharge anchor anchorLower ≤ Cstar)
    (height : ℝ) :
    ‖commonFrequencyPrunedPrimeColumn (commonFrequencyUpperWindow (anchorLower.trans ordered)) χ N excluded height‖ ≤
      (Cstar + commonFrequencyFrozenUpperSlope anchor * 1.326) +
        commonFrequencyFrozenUpperSlope anchor * (log (χ.conductor : ℝ) + log (4 + |height|)) := by
  have zeta := commonFrequency_frozenUpperZeroSum_le χ.primitiveCharacter conductor
    χ.primitiveCharacter_isPrimitive anchorLower height
  have envelope := (commonFrequency_upper_columnEnvelope_le χ conductor NPositive excludedPositive anchorLower ordered
    modulusUpper frozenCharge height).trans (add_le_add le_rfl zeta)
  have logNonnegative : 0 ≤ log (χ.conductor : ℝ) := log_nonneg (by exact_mod_cast conductor.le)
  have heightLogNonnegative : 0 ≤ log (4 + |height|) := log_nonneg (by linarith [abs_nonneg height])
  have slopeNonnegative := commonFrequency_frozenUpperSlope_nonneg anchorLower
  have spectralNonnegative : 0 ≤ commonFrequencyFrozenUpperSlope anchor *
      (log (χ.conductor : ℝ) + log (4 + |height|) + 1.326) := by positivity
  rw [← ENNReal.ofReal_add chargeNonnegative spectralNonnegative] at envelope
  have realBound := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr envelope
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (add_nonneg chargeNonnegative spectralNonnegative)] at realBound
  exact realBound.trans_eq (by ring)

#print axioms commonFrequency_upperCaps_le_frozen
#print axioms commonFrequency_upperEnvelope_le_frozen
#print axioms commonFrequency_upper_column_le

end

end ChenSections.MiddleRevised
