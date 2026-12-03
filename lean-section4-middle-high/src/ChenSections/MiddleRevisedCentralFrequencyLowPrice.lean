import ChenSections.MiddleRevisedCentralFrequencyLowTriples
import ChenSections.MiddleRevisedCentralFrequencyActualWeight
import ChenSections.MiddleRevisedPrincipalNormalizer
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Real LowerRowProof SectionFour.Directed

noncomputable section

def commonFrequencyLowLogCeiling (length : ℝ) : ℝ := (221 / 640) * length + 0.10384

def commonFrequencyLowWindowPrice (anchor offset slope mass charge length : ℝ) : ℝ :=
  (0.25457 / 4) * (offset + slope * (commonFrequencyLowLogCeiling length + 1.552)) ^ 2 *
    ((charge + mass * commonFrequencyLowLogCeiling length) / (1 - 9 / (2 * anchor)) +
      (9 / (2 * anchor)) * mass / (1 - 9 / (2 * anchor)) ^ 2)

theorem commonFrequency_lowWindowPrice_nonneg {anchor offset slope mass charge length : ℝ}
    (anchorLower : 90 ≤ anchor) (lengthLower : 90 ≤ length)
    (massNonnegative : 0 ≤ mass) (chargeNonnegative : 0 ≤ charge) :
    0 ≤ commonFrequencyLowWindowPrice anchor offset slope mass charge length := by
  have anchorPositive : 0 < anchor := by linarith
  have ellNonnegative : 0 ≤ commonFrequencyLowLogCeiling length := by unfold commonFrequencyLowLogCeiling; linarith
  have denominatorPositive : 0 < 1 - 9 / (2 * anchor) := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by linarith))
  unfold commonFrequencyLowWindowPrice
  positivity

/-- The frozen low-conductor window factor after the physical Selberg
normalization and the conductor-product bound. -/
def commonFrequencyLowNormalizedPrice (anchor offset slope mass charge length : ℝ) : ℝ :=
  (362 * (3 / 32) * 1.655 * 0.229 * 0.138 * 0.8) *
    (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor)) *
    (length / ((19 / 80) * length - 1.465)) ^ 2 *
    commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) *
    commonFrequencyLowWindowPrice anchor offset slope mass charge length *
    exp ((0.002189 - 99 / 640) * length - 2)

private theorem directedUpper {x : ℝ} (bound : Bound x) (limit : ℚ)
    (valid : bound.valid = true) (comparison : bound.hi ≤ limit) : x ≤ (limit : ℝ) :=
  (bound.sound valid).2.trans (Rat.cast_le.mpr comparison)

private theorem directedLower {x : ℝ} (bound : Bound x) (limit : ℚ)
    (valid : bound.valid = true) (comparison : limit ≤ bound.lo) : (limit : ℝ) ≤ x :=
  (Rat.cast_le.mpr comparison).trans (bound.sound valid).1

theorem commonFrequency_tau_le_lowPriceRate : commonFrequencyConductorTau ≤ 0.002189 := by
  let bound := logRational 101
  have logarithm := directedLower bound 4.6151 (by decide +kernel) (by decide +kernel)
  have denominator : (99 : ℝ) * 4.6151 ≤ 99 * log 101 := by norm_num at logarithm; linarith
  unfold commonFrequencyConductorTau
  exact (one_div_le_one_div_of_le (by norm_num) denominator).trans (by norm_num)

theorem commonFrequency_log_four_point_seven_two : (1.5518 : ℝ) ≤ log 4.72 ∧ log 4.72 ≤ 1.552 := by
  let bound := logRational 4.72
  have valid : bound.valid = true := by decide +kernel
  have lower := directedLower bound 1.5518 valid (by decide +kernel)
  have upper := directedUpper bound 1.552 valid (by decide +kernel)
  norm_num at lower upper ⊢
  exact ⟨lower, upper⟩

theorem commonFrequency_log_cut_level_le {length : ℝ} :
    log (commonFrequencyCut length * sqrt (105 * upperSwitchSelbergLevel length)) ≤
      commonFrequencyLowLogCeiling length := by
  let constant := (logRational (4 / 5)).add (((logRational 105).sub (Bound.exact 4)).divPos (Bound.exact 2))
  have constantUpper := directedUpper constant 0.10384 (by decide +kernel) (by decide +kernel)
  have positive : 0 < upperSwitchSelbergLevel length := exp_pos _
  have cutPositive : 0 < commonFrequencyCut length := by unfold commonFrequencyCut; positivity
  have radicandPositive : 0 < 105 * upperSwitchSelbergLevel length := by positivity
  rw [log_mul cutPositive.ne' (sqrt_pos.mpr radicandPositive).ne', log_sqrt radicandPositive.le,
    log_mul (by norm_num : (105 : ℝ) ≠ 0) positive.ne', upperSwitchSelbergLevel, log_exp]
  unfold commonFrequencyCut commonFrequencyLowLogCeiling
  rw [log_mul (by norm_num : (4 / 5 : ℝ) ≠ 0) (exp_pos _).ne', log_exp]
  norm_num [constant] at constantUpper
  linarith only [constantUpper]

private theorem affine_le_exponential {value slope rate distance : ℝ}
    (valueNonnegative : 0 ≤ value) (distanceNonnegative : 0 ≤ distance) (rateLower : slope ≤ rate * value) :
    value + slope * distance ≤ value * exp (rate * distance) := by
  have increase := mul_le_mul_of_nonneg_right rateLower distanceNonnegative
  have exponential := mul_le_mul_of_nonneg_left (add_one_le_exp (rate * distance)) valueNonnegative
  nlinarith only [increase, exponential]

theorem commonFrequency_lowHarmonic_growth {anchor length : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) :
    commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) ≤
      commonFrequencyHarmonicUpper (upperSwitchSelbergLevel anchor) * exp (0.012 * (length - anchor)) := by
  let harmonic := commonFrequencyHarmonicUpper (upperSwitchSelbergLevel anchor)
  let slope : ℝ := (8 / 35) * (19 / 80)
  have levelCompare : upperSwitchSelbergLevel anchor ≤ upperSwitchSelbergLevel length := by
    unfold upperSwitchSelbergLevel
    exact exp_le_exp.mpr (by linarith)
  have anchorPositive : 0 < upperSwitchSelbergLevel anchor := exp_pos _
  have lengthPositive : 0 < upperSwitchSelbergLevel length := exp_pos _
  have tailCompare : 106 / (35 * upperSwitchSelbergLevel length) ≤ 106 / (35 * upperSwitchSelbergLevel anchor) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left levelCompare (by norm_num))
  have anchorTail : 0 ≤ 106 / (35 * upperSwitchSelbergLevel anchor) := by positivity
  have affineBound : commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) ≤ harmonic + slope * (length - anchor) := by
    dsimp only [harmonic, slope, commonFrequencyHarmonicUpper, upperSwitchSelbergLevel]
    simp only [log_exp]
    dsimp only [upperSwitchSelbergLevel] at tailCompare
    linarith only [tailCompare]
  have harmonicLower : (8 / 35) * ((19 / 80) * anchor - 1.453) ≤ harmonic := by
    unfold harmonic commonFrequencyHarmonicUpper upperSwitchSelbergLevel
    rw [log_exp]
    dsimp only [upperSwitchSelbergLevel] at anchorTail
    linarith only [anchorTail]
  have rateLower : slope ≤ 0.012 * harmonic := by
    unfold slope
    linarith only [anchorLower, harmonicLower]
  exact affineBound.trans (affine_le_exponential (by linarith only [anchorLower, harmonicLower])
    (sub_nonneg.mpr ordered) rateLower)

private theorem lowWindowPrice_growth {anchor offset slope mass charge length : ℝ}
    (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length)
    (offsetNonnegative : 0 ≤ offset) (slopeNonnegative : 0 ≤ slope)
    (massNonnegative : 0 ≤ mass) (chargeNonnegative : 0 ≤ charge)
    (longRate : (221 / 640) * slope ≤ 0.009 * (offset + slope * (commonFrequencyLowLogCeiling anchor + 1.552)))
    (shortRate : ((221 / 640) * mass) / (1 - 9 / (2 * anchor)) ≤
      0.010 * ((charge + mass * commonFrequencyLowLogCeiling anchor) / (1 - 9 / (2 * anchor)) +
        (9 / (2 * anchor)) * mass / (1 - 9 / (2 * anchor)) ^ 2)) :
    commonFrequencyLowWindowPrice anchor offset slope mass charge length ≤
      commonFrequencyLowWindowPrice anchor offset slope mass charge anchor * exp (0.028 * (length - anchor)) := by
  let t := 9 / (2 * anchor)
  let long (x : ℝ) := offset + slope * (commonFrequencyLowLogCeiling x + 1.552)
  let short (x : ℝ) := (charge + mass * commonFrequencyLowLogCeiling x) / (1 - t) + t * mass / (1 - t) ^ 2
  have tNonnegative : 0 ≤ t := div_nonneg (by norm_num) (by linarith)
  have tLessOne : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have cutoffPositive : 0 < 1 - t := sub_pos.mpr tLessOne
  have ellNonnegative {x : ℝ} (lower : anchor ≤ x) : 0 ≤ commonFrequencyLowLogCeiling x :=
    by unfold commonFrequencyLowLogCeiling; linarith
  have longNonnegative {x : ℝ} (lower : anchor ≤ x) : 0 ≤ long x := by
    unfold long
    have := ellNonnegative lower
    positivity
  have shortNonnegative {x : ℝ} (lower : anchor ≤ x) : 0 ≤ short x := by
    unfold short
    have := ellNonnegative lower
    positivity
  have longBound : long length ≤ long anchor * exp (0.009 * (length - anchor)) := by
    rw [show long length = long anchor + ((221 / 640) * slope) * (length - anchor) by
      unfold long commonFrequencyLowLogCeiling; ring]
    exact affine_le_exponential (longNonnegative le_rfl) (sub_nonneg.mpr ordered) longRate
  have shortBound : short length ≤ short anchor * exp (0.010 * (length - anchor)) := by
    rw [show short length = short anchor + (((221 / 640) * mass) / (1 - t)) * (length - anchor) by
      unfold short commonFrequencyLowLogCeiling; ring]
    exact affine_le_exponential (shortNonnegative le_rfl) (sub_nonneg.mpr ordered) shortRate
  change (0.25457 / 4) * (long length) ^ 2 * short length ≤
    (0.25457 / 4) * (long anchor) ^ 2 * short anchor * exp (0.028 * (length - anchor))
  calc
    _ ≤ (0.25457 / 4) * (long anchor * exp (0.009 * (length - anchor))) ^ 2 *
        (short anchor * exp (0.010 * (length - anchor))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (longNonnegative ordered) longBound 2) (by norm_num))
        shortBound (shortNonnegative ordered) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_two (exp _), ← exp_add]
      rw [show (0.009 : ℝ) * (length - anchor) + 0.009 * (length - anchor) = 0.018 * (length - anchor) by ring]
      rw [show exp (0.028 * (length - anchor)) =
        exp (0.018 * (length - anchor)) * exp (0.010 * (length - anchor)) by rw [← exp_add]; congr 1; ring]
      ring

private theorem lowNormalizedPrice_growth {anchor offset slope mass charge length : ℝ}
    (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length)
    (windowNonnegative : 0 ≤ commonFrequencyLowWindowPrice anchor offset slope mass charge length)
    (windowAnchorNonnegative : 0 ≤ commonFrequencyLowWindowPrice anchor offset slope mass charge anchor)
    (windowGrowth : commonFrequencyLowWindowPrice anchor offset slope mass charge length ≤
      commonFrequencyLowWindowPrice anchor offset slope mass charge anchor * exp (0.028 * (length - anchor))) :
    commonFrequencyLowNormalizedPrice anchor offset slope mass charge length ≤
      commonFrequencyLowNormalizedPrice anchor offset slope mass charge anchor * exp (-0.105 * (length - anchor)) := by
  let normalization := (362 * (3 / 32) * 1.655 * 0.229 * 0.138 * 0.8) *
    (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor))
  let ratio (x : ℝ) := (x / ((19 / 80) * x - 1.465)) ^ 2
  let harmonic (x : ℝ) := commonFrequencyHarmonicUpper (upperSwitchSelbergLevel x)
  let window := commonFrequencyLowWindowPrice anchor offset slope mass charge
  let distance := length - anchor
  let decay : ℝ := 0.002189 - 99 / 640
  have errorPositive : 0 < 1 - upperSwitchEulerError anchor := by linarith [upperSwitchEulerError_le anchorLower]
  have correctionNonnegative := (upperSwitchEulerCorrection_bounds anchorLower).1
  have normalizationNonnegative : 0 ≤ normalization := by unfold normalization; positivity
  have lengthLower := anchorLower.trans ordered
  have ratioAnchorPositive : 0 < (19 / 80) * anchor - 1.465 := by linarith
  have ratioLengthPositive : 0 < (19 / 80) * length - 1.465 := by linarith
  have ratioBound : ratio length ≤ ratio anchor := by
    unfold ratio
    apply pow_le_pow_left₀ (div_nonneg (by linarith) ratioLengthPositive.le) _ 2
    apply (div_le_div_iff₀ ratioLengthPositive ratioAnchorPositive).mpr
    nlinarith only [ordered]
  have harmonicNonnegative {x : ℝ} (lower : 90 ≤ x) : 0 ≤ harmonic x :=
    zero_le_one.trans (commonFrequency_harmonicUpper_ge_one
      ((by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lower)))
  have harmonicBound := commonFrequency_lowHarmonic_growth anchorLower ordered
  have productBound : ratio length * harmonic length * window length ≤
      ratio anchor * (harmonic anchor * exp (0.012 * distance)) * (window anchor * exp (0.028 * distance)) :=
    mul_le_mul (mul_le_mul ratioBound harmonicBound (harmonicNonnegative lengthLower) (sq_nonneg _))
      windowGrowth windowNonnegative (by positivity [harmonicNonnegative anchorLower])
  have centerNonnegative : 0 ≤ commonFrequencyLowNormalizedPrice anchor offset slope mass charge anchor := by
    change 0 ≤ normalization * ratio anchor * harmonic anchor * window anchor * exp (decay * anchor - 2)
    have := harmonicNonnegative anchorLower
    positivity
  change normalization * ratio length * harmonic length * window length * exp (decay * length - 2) ≤ _
  calc
    _ = normalization * (ratio length * harmonic length * window length) * exp (decay * length - 2) := by ring
    _ ≤ normalization * (ratio anchor * (harmonic anchor * exp (0.012 * distance)) *
        (window anchor * exp (0.028 * distance))) * exp (decay * length - 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left productBound normalizationNonnegative) (exp_pos _).le
    _ = commonFrequencyLowNormalizedPrice anchor offset slope mass charge anchor * exp ((decay + 0.04) * distance) := by
      have exponent : exp (0.012 * distance) * exp (0.028 * distance) * exp (decay * length - 2) =
          exp (decay * anchor - 2) * exp ((decay + 0.04) * distance) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        unfold distance
        ring
      calc
        _ = normalization * ratio anchor * harmonic anchor * window anchor *
            (exp (0.012 * distance) * exp (0.028 * distance) * exp (decay * length - 2)) := by ring
        _ = _ := by
          rw [exponent]
          change _ = normalization * ratio anchor * harmonic anchor * window anchor * exp (decay * anchor - 2) *
            exp ((decay + 0.04) * distance)
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold distance decay; nlinarith only [ordered])) centerNonnegative

private def expEnclosure {x : ℝ} (input : Bound x) : Bound (exp x) :=
  let rounded := roundAt input 22
  let lower := expRational rounded.lo
  let upper := expRational rounded.hi
  { lo := lower.lo
    hi := upper.hi
    valid := rounded.valid && (lower.valid && upper.valid)
    sound proof := by
      obtain ⟨inputValid, endpointValid⟩ := Bool.and_eq_true_iff.mp proof
      obtain ⟨lowerValid, upperValid⟩ := Bool.and_eq_true_iff.mp endpointValid
      exact ⟨(lower.sound lowerValid).1.trans (exp_le_exp.mpr (rounded.sound inputValid).1),
        (exp_le_exp.mpr (rounded.sound inputValid).2).trans (upper.sound upperValid).2⟩ }

private def lowWindowPriceRational (anchor offset slope mass charge length : ℚ) : ℚ :=
  let ell := (221 / 640) * length + 0.10384
  (0.25457 / 4) * (offset + slope * (ell + 1.552)) ^ 2 *
    ((charge + mass * ell) / (1 - 9 / (2 * anchor)) + (9 / (2 * anchor)) * mass / (1 - 9 / (2 * anchor)) ^ 2)

private def lowNormalizedPriceEnclosure (s offset slope mass charge : ℚ) :
    Bound (commonFrequencyLowNormalizedPrice (s : ℝ) (offset : ℝ) (slope : ℝ) (mass : ℝ) (charge : ℝ) (s : ℝ)) :=
  let exponent : ℚ := (3 / 32) * s
  let physicalGate := expRational exponent
  let softenedGate := expRational (exponent - 1 / 80)
  let numerator := expEnclosure (((Bound.exact (3 / 32)).mul (physicalGate.sub (Bound.exact 2))).invPos)
  let denominator := (Bound.exact 1).sub ((softenedGate.sub (Bound.exact 2)).invPos)
  let correction := numerator.divPos (denominator.mul denominator)
  let discrepancy := maxBound (expTimes (2 / exponent) (-exponent / 2)) (Bound.exact 0.000222)
  let ratio := Bound.exact ((s / ((19 / 80) * s - 1.465)) ^ 2)
  let harmonic := (Bound.exact ((8 / 35) * ((19 / 80) * s - 1.453))).add
    (expTimes (106 / 35) (4 - (19 / 80) * s))
  let window := Bound.exact (lowWindowPriceRational s offset slope mass charge s)
  let decay := expRational ((0.002189 - 99 / 640) * s - 2)
  ((((Bound.exact (362 * (3 / 32) * 1.655 * 0.229 * 0.138 * 0.8)).mul
    (correction.divPos ((Bound.exact 1).sub discrepancy))).mul ratio).mul (harmonic.mul (window.mul decay))).transport (by
      unfold commonFrequencyLowNormalizedPrice upperSwitchEulerCorrection upperSwitchEulerError
        upperSwitchSelbergLevel commonFrequencyHarmonicUpper commonFrequencyLowWindowPrice commonFrequencyLowLogCeiling
        lowWindowPriceRational
      dsimp [exponent, physicalGate, softenedGate, numerator, denominator, correction, discrepancy, ratio, harmonic, window, decay]
      push_cast
      rw [log_exp]
      rw [show (4 : ℝ) - (19 / 80) * (s : ℝ) = -((19 / 80) * (s : ℝ) - 4) by ring, exp_neg]
      rw [show 2 / ((3 / 32) * (s : ℝ)) * exp (-((3 / 32) * (s : ℝ)) / 2) =
        2 * exp (-((3 / 32) * (s : ℝ)) / 2) / ((3 / 32) * (s : ℝ)) by ring]
      rw [pow_two (1 - 1 / (exp ((3 / 32) * (s : ℝ) - 1 / 80) - 2))]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_lowPrice_ninety_le {length : ℝ} (lengthLower : 90 ≤ length) :
    commonFrequencyLowNormalizedPrice 90 1.84523 0.209 0.61304 4.212 length ≤
      0.002331662 * exp (-0.105 * (length - 90)) := by
  let bound := lowNormalizedPriceEnclosure 90 1.84523 0.209 0.61304 4.212
  have endpoint : commonFrequencyLowNormalizedPrice 90 1.84523 0.209 0.61304 4.212 90 ≤ 0.002331662 := by
    have checked := directedUpper bound 0.002331662 (by decide +kernel) (by decide +kernel)
    norm_num at checked ⊢
    exact checked
  have positive {x : ℝ} (lower : 90 ≤ x) : 0 ≤ commonFrequencyLowWindowPrice 90 1.84523 0.209 0.61304 4.212 x := by
    have ell : 0 ≤ commonFrequencyLowLogCeiling x := by unfold commonFrequencyLowLogCeiling; linarith
    unfold commonFrequencyLowWindowPrice
    positivity
  exact (lowNormalizedPrice_growth le_rfl lengthLower (positive lengthLower) (positive le_rfl)
    (lowWindowPrice_growth le_rfl lengthLower (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [commonFrequencyLowLogCeiling]) (by norm_num [commonFrequencyLowLogCeiling]))).trans
    (mul_le_mul_of_nonneg_right endpoint (exp_pos _).le)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_lowPrice_oneHundredFive_le {length : ℝ} (lengthLower : 105 ≤ length) :
    commonFrequencyLowNormalizedPrice 105 1.83139 0.20756 0.53530 3.592 length ≤
      0.000332889 * exp (-0.105 * (length - 105)) := by
  let bound := lowNormalizedPriceEnclosure 105 1.83139 0.20756 0.53530 3.592
  have endpoint : commonFrequencyLowNormalizedPrice 105 1.83139 0.20756 0.53530 3.592 105 ≤ 0.000332889 := by
    have checked := directedUpper bound 0.000332889 (by decide +kernel) (by decide +kernel)
    norm_num at checked ⊢
    exact checked
  have positive {x : ℝ} (lower : 105 ≤ x) : 0 ≤ commonFrequencyLowWindowPrice 105 1.83139 0.20756 0.53530 3.592 x := by
    have ell : 0 ≤ commonFrequencyLowLogCeiling x := by unfold commonFrequencyLowLogCeiling; linarith
    unfold commonFrequencyLowWindowPrice
    positivity
  have growth := lowWindowPrice_growth (by norm_num : (90 : ℝ) ≤ 105) lengthLower
    (by norm_num : (0 : ℝ) ≤ 1.83139) (by norm_num : (0 : ℝ) ≤ 0.20756)
    (by norm_num : (0 : ℝ) ≤ 0.53530) (by norm_num : (0 : ℝ) ≤ 3.592)
    (by norm_num [commonFrequencyLowLogCeiling]) (by norm_num [commonFrequencyLowLogCeiling])
  exact (lowNormalizedPrice_growth (by norm_num : (90 : ℝ) ≤ 105) lengthLower
    (positive lengthLower) (positive le_rfl) growth).trans (mul_le_mul_of_nonneg_right endpoint (exp_pos _).le)

/-- Insert the low-conductor count into the frozen R009 nonprincipal normalizer. -/
theorem commonFrequency_lowPrice_from_normalizer {N : ℕ} (NPositive : 0 < N)
    {anchor offset slope mass charge : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (windowNonnegative : 0 ≤ commonFrequencyLowWindowPrice anchor offset slope mass charge (log (N : ℝ))) :
    let length := log (N : ℝ)
    let level := upperSwitchSelbergLevel length
    (362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchSelbergLargeCorrection N 7 *
      upperSwitchEulerCorrection anchor / ((1 - upperSwitchEulerError anchor) * (log level + 2.535) ^ 2)) *
      (commonFrequencyLowWindowPrice anchor offset slope mass charge length *
        (0.229 * (0.138 * commonFrequencyHarmonicUpper level * commonFrequencyCut length * sqrt level))) ≤
      commonFrequencyLowNormalizedPrice anchor offset slope mass charge length := by
  let length := log (N : ℝ)
  let level := upperSwitchSelbergLevel length
  let window := commonFrequencyLowWindowPrice anchor offset slope mass charge length
  let factor := (362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchEulerCorrection anchor /
       ((1 - upperSwitchEulerError anchor) * (log level + 2.535) ^ 2)) *
      (window * (0.229 * (0.138 * commonFrequencyHarmonicUpper level * commonFrequencyCut length * sqrt level)))
  have lengthLower := anchorLower.trans ordered
  have lengthNonnegative : 0 ≤ length := by linarith
  have errorPositive : 0 < 1 - upperSwitchEulerError anchor := by linarith [upperSwitchEulerError_le anchorLower]
  have correctionNonnegative := (upperSwitchEulerCorrection_bounds anchorLower).1
  have harmonicNonnegative : 0 ≤ commonFrequencyHarmonicUpper level := zero_le_one.trans
    (commonFrequency_harmonicUpper_ge_one ((by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lengthLower)))
  have cutNonnegative : 0 ≤ commonFrequencyCut length := by unfold commonFrequencyCut; positivity
  have factorNonnegative : 0 ≤ factor := by unfold factor; positivity
  have productBound := (commonFrequency_actual_conductor_product_le NPositive).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right commonFrequency_tau_le_lowPriceRate
      lengthNonnegative)) (by norm_num : (0 : ℝ) ≤ 1.655))
  have rootCut : exp (-length / 2) * exp (0.002189 * length) * commonFrequencyCut length * sqrt level =
      0.8 * exp ((0.002189 - 99 / 640) * length - 2) := by
    have rootLevel : sqrt level = exp (1 / 2 * ((19 / 80) * length - 4)) := by
      unfold level upperSwitchSelbergLevel
      rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp]
      congr 1
      ring
    unfold commonFrequencyCut
    rw [rootLevel]
    rw [show exp ((0.002189 - 99 / 640) * length - 2) =
      exp (-length / 2) * exp (0.002189 * length) * exp ((1 - 3 / 32) / 4 * length) *
        exp (1 / 2 * ((19 / 80) * length - 4)) by
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring]
    ring
  change _ ≤ commonFrequencyLowNormalizedPrice anchor offset slope mass charge length
  calc
    _ = factor * upperSwitchSelbergLargeCorrection N 7 := by unfold factor window; ring
    _ ≤ factor * (1.655 * exp (0.002189 * length)) := mul_le_mul_of_nonneg_left productBound factorNonnegative
    _ = _ := by
      unfold factor commonFrequencyLowNormalizedPrice
      rw [show log level + 2.535 = (19 / 80) * length - 1.465 by unfold level upperSwitchSelbergLevel; rw [log_exp]; ring]
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
      calc
        _ = (362 * (3 / 32) * 1.655 * 0.229 * 0.138) *
          (upperSwitchEulerCorrection anchor * (1 - upperSwitchEulerError anchor)⁻¹) *
          (length * ((19 / 80) * length - 1.465)⁻¹) ^ 2 * commonFrequencyHarmonicUpper level * window *
          (exp (-length / 2) * exp (0.002189 * length) * commonFrequencyCut length * sqrt level) := by ring
        _ = _ := by rw [rootCut]; unfold level window; ring

#print axioms commonFrequency_lowPrice_ninety_le
#print axioms commonFrequency_lowPrice_oneHundredFive_le
#print axioms commonFrequency_lowPrice_from_normalizer

end

end ChenSections.MiddleRevised
