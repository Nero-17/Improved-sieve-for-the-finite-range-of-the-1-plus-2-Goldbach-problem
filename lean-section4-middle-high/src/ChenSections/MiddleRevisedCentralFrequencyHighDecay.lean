import ChenSections.MiddleRevisedCentralFrequencyHighPrice
import ChenSections.MiddleRevisedCentralSwitchedPrice

namespace ChenSections.MiddleRevised

open Real SectionFour.Directed

noncomputable section

private theorem commonFrequency_high_log105_lower : (4.65 : ℝ) ≤ log 105 := by
  have bound := (logRational 105).sound (by decide +kernel)
  have comparison : (4.65 : ℚ) ≤ (logRational 105).lo := by decide +kernel
  calc
    (4.65 : ℝ) = ((4.65 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := (Rat.cast_le.mpr comparison).trans bound.1

private theorem commonFrequency_high_level_split {anchor length : ℝ} :
    upperSwitchSelbergLevel length = upperSwitchSelbergLevel anchor * exp ((19 / 80) * (length - anchor)) := by
  unfold upperSwitchSelbergLevel
  rw [← exp_add]
  congr 1
  ring

private theorem commonFrequency_high_minimum_log (length : ℝ) :
    log (commonFrequencyMinimumConductor length) =
      (69 / 640) * length + 2 + log (4 / 5) - log 105 / 2 := by
  have levelPositive : 0 < upperSwitchSelbergLevel length := exp_pos _
  have cutPositive : 0 < commonFrequencyCut length := by unfold commonFrequencyCut; positivity
  have radicand : 0 < 105 * upperSwitchSelbergLevel length := mul_pos (by norm_num) levelPositive
  unfold commonFrequencyMinimumConductor
  rw [log_div cutPositive.ne' (sqrt_pos.mpr radicand).ne', log_sqrt radicand.le,
    log_mul (by norm_num) levelPositive.ne']
  unfold commonFrequencyCut upperSwitchSelbergLevel
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp, log_exp]
  ring

private theorem commonFrequency_high_minimum_positive (length : ℝ) : 0 < commonFrequencyMinimumConductor length := by
  unfold commonFrequencyMinimumConductor commonFrequencyCut upperSwitchSelbergLevel
  positivity

private theorem commonFrequency_high_minimum_split {anchor length : ℝ} :
    commonFrequencyMinimumConductor length = commonFrequencyMinimumConductor anchor * exp ((69 / 640) * (length - anchor)) := by
  nth_rw 1 [← exp_log (commonFrequency_high_minimum_positive length)]
  nth_rw 1 [← exp_log (commonFrequency_high_minimum_positive anchor)]
  rw [← exp_add, commonFrequency_high_minimum_log, commonFrequency_high_minimum_log]
  congr 1
  ring

private theorem commonFrequency_high_width_formula (length : ℝ) :
    commonFrequencyConductorLogWidth length = (83 / 640) * length - 6 + log 105 / 2 - log (4 / 5) := by
  have levelNe : upperSwitchSelbergLevel length ≠ 0 := (exp_pos _).ne'
  unfold commonFrequencyConductorLogWidth
  rw [log_div levelNe (commonFrequency_high_minimum_positive length).ne', commonFrequency_high_minimum_log,
    upperSwitchSelbergLevel, log_exp]
  ring

private theorem commonFrequency_high_width_growth {anchor length : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) :
    commonFrequencyConductorLogWidth length ≤
      commonFrequencyConductorLogWidth anchor * exp (0.017 * (length - anchor)) := by
  have widthLower : 8 ≤ commonFrequencyConductorLogWidth anchor := by
    rw [commonFrequency_high_width_formula]
    have charge := log_le_sub_one_of_pos (show 0 < (4 / 5 : ℝ) by norm_num)
    linarith only [anchorLower, commonFrequency_high_log105_lower, charge]
  have slope : (83 / 640 : ℝ) ≤ 0.017 * commonFrequencyConductorLogWidth anchor := by linarith
  have delta : 0 ≤ length - anchor := sub_nonneg.mpr ordered
  have multiplier := mul_le_mul_of_nonneg_left (add_one_le_exp (0.017 * (length - anchor)))
    (show 0 ≤ commonFrequencyConductorLogWidth anchor by linarith)
  have affine : commonFrequencyConductorLogWidth length = commonFrequencyConductorLogWidth anchor +
      (83 / 640) * (length - anchor) := by simp only [commonFrequency_high_width_formula]; ring
  rw [affine]
  nlinarith only [mul_le_mul_of_nonneg_right slope delta, multiplier]

private theorem commonFrequency_high_harmonic_nonneg {length : ℝ} (lower : 90 ≤ length) :
    0 ≤ commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) :=
  zero_le_one.trans (commonFrequency_harmonicUpper_ge_one
    ((by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lower)))

private theorem commonFrequency_high_quotient_decreasing {numerator cap denominator base grow decay distance : ℝ}
    (basePos : 0 < base) (capNonneg : 0 ≤ cap) (distanceNonneg : 0 ≤ distance)
    (rates : grow ≤ decay) (numeratorBound : numerator ≤ cap * exp (grow * distance))
    (denominatorEq : denominator = base * exp (decay * distance)) : numerator / denominator ≤ cap / base := by
  rw [denominatorEq]
  calc
    _ ≤ (cap * exp (grow * distance)) / (base * exp (decay * distance)) :=
      div_le_div_of_nonneg_right numeratorBound (by positivity)
    _ = (cap / base) * exp ((grow - decay) * distance) := by
      rw [sub_mul, exp_sub]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr rates) distanceNonneg))

/-- The endpoint interval charge remains within the original group width at every later row. -/
theorem commonFrequency_harmonicEndpointRatio_full_le_one {length : ℝ} (lengthLower : 90 ≤ length) :
    0.237 + 1100 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) /
      commonFrequencyMinimumConductor length ≤ 1 := by
  have comparison := commonFrequency_high_quotient_decreasing (commonFrequency_high_minimum_positive 90)
    (commonFrequency_high_harmonic_nonneg (show (90 : ℝ) ≤ 90 from le_rfl))
    (sub_nonneg.mpr lengthLower) (by norm_num : (0.012 : ℝ) ≤ 69 / 640)
    (commonFrequency_lowHarmonic_growth le_rfl lengthLower) commonFrequency_high_minimum_split
  have frozen := commonFrequency_harmonicEndpointRatio_le_one (length := 90) le_rfl (by norm_num)
  simp only [mul_div_assoc] at frozen ⊢
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left comparison (by norm_num : (0 : ℝ) ≤ 1100))).trans frozen

/-- Both constant conductor contributions decrease from the frozen row. -/
theorem commonFrequency_high_constant_terms_le {anchor length : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) :
    let harmonic (x : ℝ) := commonFrequencyHarmonicUpper (upperSwitchSelbergLevel x)
    commonFrequencyConductorA (upperSwitchSelbergLevel length) (harmonic length) ≤
        commonFrequencyConductorA (upperSwitchSelbergLevel anchor) (harmonic anchor) ∧
      commonFrequencyConductorB (upperSwitchSelbergLevel length) (harmonic length) ≤
        commonFrequencyConductorB (upperSwitchSelbergLevel anchor) (harmonic anchor) := by
  intro harmonic
  have harmonicPos : 0 ≤ harmonic length := commonFrequency_high_harmonic_nonneg (anchorLower.trans ordered)
  have harmonicSquare : harmonic length ^ 2 ≤ harmonic anchor ^ 2 * exp (0.024 * (length - anchor)) := by
    refine (pow_le_pow_left₀ harmonicPos (commonFrequency_lowHarmonic_growth anchorLower ordered) 2).trans_eq ?_
    rw [mul_pow, pow_two (exp _), ← exp_add]
    congr 1
    ring
  have ratio := commonFrequency_high_quotient_decreasing (exp_pos ((19 / 80) * anchor - 4)) (sq_nonneg (harmonic anchor))
    (sub_nonneg.mpr ordered) (by norm_num : (0.024 : ℝ) ≤ 19 / 80) harmonicSquare commonFrequency_high_level_split
  have first : commonFrequencyConductorA (upperSwitchSelbergLevel length) (harmonic length) ≤
      commonFrequencyConductorA (upperSwitchSelbergLevel anchor) (harmonic anchor) := by
    unfold commonFrequencyConductorA
    rw [mul_div_assoc, mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ratio
      (show (0 : ℝ) ≤ 1100 * exp (1 / 18) by positivity))
  refine ⟨first, ?_⟩
  unfold commonFrequencyConductorB
  rw [mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left first (by norm_num)) (mul_le_mul_of_nonneg_left ratio (by positivity))

theorem commonFrequency_high_conductorA_nonneg (length : ℝ) :
    0 ≤ commonFrequencyConductorA (upperSwitchSelbergLevel length)
      (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length)) := by
  unfold commonFrequencyConductorA upperSwitchSelbergLevel
  positivity

theorem commonFrequency_high_lengthTerm_decay {anchor length shortMass : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) (shortPositive : 0 < shortMass) :
    commonFrequencyHighLengthTerm length anchor shortMass ≤
      commonFrequencyHighLengthTerm anchor anchor shortMass * exp (-0.06 * (length - anchor)) := by
  let level := upperSwitchSelbergLevel
  let harmonic (x : ℝ) := commonFrequencyHarmonicUpper (level x)
  let shortTop := commonFrequencyHighShortTop
  let beta := commonFrequencyShortBeta anchor shortMass
  let width := commonFrequencyConductorLogWidth
  let minimum := commonFrequencyMinimumConductor
  let distance := length - anchor
  have lower := anchorLower.trans ordered
  have distanceNonneg : 0 ≤ distance := sub_nonneg.mpr ordered
  have betaNonneg : 0 ≤ beta := commonFrequency_short_beta_nonneg anchorLower shortPositive
  have harmonicNonneg : 0 ≤ harmonic length := commonFrequency_high_harmonic_nonneg lower
  have harmonicAnchorNonneg : 0 ≤ harmonic anchor := commonFrequency_high_harmonic_nonneg anchorLower
  have widthNonneg : 0 ≤ width length := commonFrequency_conductorLogWidth_nonneg lower
  have widthAnchorNonneg : 0 ≤ width anchor := commonFrequency_conductorLogWidth_nonneg anchorLower
  have minimumPositive : 0 < minimum length := commonFrequency_high_minimum_positive length
  have minimumAnchorPositive : 0 < minimum anchor := commonFrequency_high_minimum_positive anchor
  have levelPositive : ∀ x, 0 < level x := fun _ => exp_pos _
  have topPositive : ∀ x, 0 < shortTop x := fun _ => exp_pos _
  have reciprocal := commonFrequency_high_quotient_decreasing minimumAnchorPositive harmonicAnchorNonneg
    distanceNonneg (by norm_num : (0.012 : ℝ) ≤ 69 / 640)
      (commonFrequency_lowHarmonic_growth anchorLower ordered) commonFrequency_high_minimum_split
  have harmonicCubed : harmonic length ^ 3 ≤ harmonic anchor ^ 3 * exp (0.036 * distance) := by
    refine (pow_le_pow_left₀ harmonicNonneg (commonFrequency_lowHarmonic_growth anchorLower ordered) 3).trans_eq ?_
    rw [mul_pow, show (exp (0.012 * distance)) ^ 3 = exp (0.036 * distance) by
      rw [pow_succ, pow_two, ← exp_add, ← exp_add]
      congr 1
      ring]
  have linear : 0.237 * width length + 1100 * harmonic length / minimum length ≤
      (0.237 * width anchor + 1100 * harmonic anchor / minimum anchor) * exp (0.017 * distance) := by
    rw [add_mul, mul_div_assoc, mul_div_assoc]
    apply add_le_add
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (commonFrequency_high_width_growth anchorLower ordered) (by norm_num)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (reciprocal.trans (le_mul_of_one_le_right (by positivity)
          (one_le_exp_iff.mpr (mul_nonneg (by norm_num) distanceNonneg)))) (by norm_num)
  have topSplit : shortTop length = shortTop anchor * exp ((17 / 48) * distance) := by
    unfold shortTop commonFrequencyHighShortTop distance
    rw [← exp_add]
    congr 1
    ring
  have levelSplit : level length = level anchor * exp ((19 / 80) * distance) := commonFrequency_high_level_split
  have topRatio : shortTop length * beta / (2 * level length ^ 2) =
      (shortTop anchor * beta / (2 * level anchor ^ 2)) * exp (((17 / 48) - 2 * (19 / 80)) * distance) := by
    rw [levelSplit, topSplit, mul_pow, pow_two (exp _), ← exp_add, sub_mul, exp_sub,
      show (19 / 80 : ℝ) * distance + (19 / 80) * distance = (2 * (19 / 80)) * distance by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have rate : exp (0.036 * distance) * exp (((17 / 48) - 2 * (19 / 80)) * distance) * exp (0.017 * distance) ≤
      exp (-0.06 * distance) := by
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith only [distanceNonneg])
  have leftNonneg : 0 ≤ 0.237 * width length + 1100 * harmonic length / minimum length := by positivity
  have rightNonneg : 0 ≤ 0.237 * width anchor + 1100 * harmonic anchor / minimum anchor := by positivity
  have termNonneg (x : ℝ) : 0 ≤ shortTop x * beta / (2 * level x ^ 2) :=
    div_nonneg (mul_nonneg (topPositive x).le betaNonneg) (mul_nonneg (by norm_num) (sq_nonneg _))
  have frozenNonneg : 0 ≤ commonFrequencyHighLengthTerm anchor anchor shortMass := by
    change 0 ≤ (17 / 225) * (exp (1 / 6) * harmonic anchor ^ 3 *
      (shortTop anchor * beta / (2 * level anchor ^ 2)) *
      (0.237 * width anchor + 1100 * harmonic anchor / minimum anchor))
    exact mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg harmonicAnchorNonneg _)) (termNonneg anchor)) rightNonneg)
  change (17 / 225) * (exp (1 / 6) * harmonic length ^ 3 *
      (shortTop length * beta / (2 * level length ^ 2)) *
      (0.237 * width length + 1100 * harmonic length / minimum length)) ≤ _
  calc
    _ ≤ (17 / 225) * (exp (1 / 6) * (harmonic anchor ^ 3 * exp (0.036 * distance)) *
        (shortTop length * beta / (2 * level length ^ 2)) *
        ((0.237 * width anchor + 1100 * harmonic anchor / minimum anchor) * exp (0.017 * distance))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left harmonicCubed (exp_pos _).le) (termNonneg length)) linear leftNonneg
        (mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (pow_nonneg harmonicAnchorNonneg _) (exp_pos _).le))
          (termNonneg length))) (by norm_num)
    _ = commonFrequencyHighLengthTerm anchor anchor shortMass *
        (exp (0.036 * distance) * exp (((17 / 48) - 2 * (19 / 80)) * distance) * exp (0.017 * distance)) := by
      rw [topRatio]
      change _ = ((17 / 225) * (exp (1 / 6) * harmonic anchor ^ 3 *
        (shortTop anchor * beta / (2 * level anchor ^ 2)) *
        (0.237 * width anchor + 1100 * harmonic anchor / minimum anchor))) * _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rate frozenNonneg

private theorem commonFrequency_high_moment_formula (length : ℝ) :
    commonFrequencyHighLogMoment length = log 105 + 2 * ((19 / 80) * length - 4) + log 9.44 := by
  have levelNonzero : upperSwitchSelbergLevel length ≠ 0 := (exp_pos _).ne'
  unfold commonFrequencyHighLogMoment
  rw [log_mul (by norm_num) (pow_ne_zero 2 levelNonzero), log_pow, upperSwitchSelbergLevel, log_exp]
  norm_num

theorem commonFrequency_high_mellinPrice_growth {anchor length shortMass longMass offset slope growth : ℝ}
    (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope)
    (growthNonneg : 0 ≤ growth) (growthLarge : (19 / 40 : ℝ) ≤ growth * commonFrequencyHighLogMoment anchor) :
    commonFrequencyHighMellinPrice shortMass longMass offset slope length ≤
      commonFrequencyHighMellinPrice shortMass longMass offset slope anchor * exp (growth * (length - anchor)) := by
  have momentNonneg : 0 ≤ commonFrequencyHighLogMoment anchor := by
    rw [commonFrequency_high_moment_formula]
    linarith only [anchorLower, commonFrequency_high_log105_lower, log_nonneg (show (1 : ℝ) ≤ 9.44 by norm_num)]
  have affineNonneg : 0 ≤ offset + slope * commonFrequencyHighLogMoment anchor := by positivity
  have affineRate : slope * (19 / 40) ≤ growth * (offset + slope * commonFrequencyHighLogMoment anchor) := by
    nlinarith only [mul_le_mul_of_nonneg_left growthLarge slopeNonneg, mul_nonneg growthNonneg offsetNonneg]
  have distanceNonneg : 0 ≤ length - anchor := sub_nonneg.mpr ordered
  have affine : offset + slope * commonFrequencyHighLogMoment length =
      (offset + slope * commonFrequencyHighLogMoment anchor) + (slope * (19 / 40)) * (length - anchor) := by
    simp only [commonFrequency_high_moment_formula]
    ring
  unfold commonFrequencyHighMellinPrice
  rw [affine, mul_assoc ((0.25457 / 4) * sqrt (shortMass * longMass))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have rate := mul_le_mul_of_nonneg_right affineRate distanceNonneg
  have exponential := mul_le_mul_of_nonneg_left (add_one_le_exp (growth * (length - anchor))) affineNonneg
  nlinarith only [rate, exponential]

theorem commonFrequency_high_mellinRate_ninety : (19 / 40 : ℝ) ≤ 0.0121 * commonFrequencyHighLogMoment 90 := by
  rw [commonFrequency_high_moment_formula]
  linarith only [commonFrequency_high_log105_lower, log_nonneg (show (1 : ℝ) ≤ 9.44 by norm_num)]

theorem commonFrequency_high_mellinRate_oneHundredFive : (19 / 40 : ℝ) ≤ 0.01022 * commonFrequencyHighLogMoment 105 := by
  rw [commonFrequency_high_moment_formula]
  linarith only [commonFrequency_high_log105_lower, log_nonneg (show (1 : ℝ) ≤ 9.44 by norm_num)]

theorem commonFrequency_high_shortCountSqrt_le {shortCap lengthCap distance : ℝ}
    (lengthCapNonneg : 0 ≤ lengthCap) (distanceNonneg : 0 ≤ distance) :
    sqrt (shortCap + lengthCap * exp (-0.06 * distance)) ≤ sqrt (shortCap + lengthCap) := by
  apply sqrt_le_sqrt
  have exponential := exp_le_one_iff.mpr (show -0.06 * distance ≤ 0 by linarith only [distanceNonneg])
  exact add_le_add le_rfl (mul_le_of_le_one_right lengthCapNonneg exponential)

theorem commonFrequency_high_shortCountSqrt_decay {shortCap lengthCap distance : ℝ}
    (shortCapNonneg : 0 ≤ shortCap) (dominates : shortCap ≤ lengthCap) (distanceNonneg : 0 ≤ distance)
    (distanceLe : distance ≤ 15) :
    sqrt (shortCap + lengthCap * exp (-0.06 * distance)) ≤
      sqrt (shortCap + lengthCap) * exp (-0.0105 * distance) := by
  have lengthCapNonneg := shortCapNonneg.trans dominates
  have exponential := exp_le_one_iff.mpr (show -0.06 * distance ≤ 0 by linarith only [distanceNonneg])
  have addBound : shortCap + lengthCap * exp (-0.06 * distance) ≤
      (shortCap + lengthCap) * ((1 + exp (-0.06 * distance)) / 2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr dominates) (sub_nonneg.mpr exponential)]
  calc
    _ ≤ _ := sqrt_le_sqrt addBound
    _ = sqrt (shortCap + lengthCap) * sqrt ((1 + exp (-0.06 * distance)) / 2) := by
      rw [sqrt_mul (add_nonneg shortCapNonneg lengthCapNonneg)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (centralLengthExtra_sqrt_le distanceNonneg distanceLe) (sqrt_nonneg _)

/-- Transfer the directed anchor caps to the current log length using the actual high conductor formula. -/
theorem commonFrequency_highPrice_decay {anchor length shortMass longMass offset slope mellinCap longCap shortCap lengthCap
    growth extra decay : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) (shortPositive : 0 < shortMass)
    (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope) (growthNonneg : 0 ≤ growth)
    (growthLarge : (19 / 40 : ℝ) ≤ growth * commonFrequencyHighLogMoment anchor)
    (mellinAtAnchor : commonFrequencyHighMellinPrice shortMass longMass offset slope anchor ≤ mellinCap)
    (longAtAnchor : commonFrequencyConductorA (upperSwitchSelbergLevel anchor)
      (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel anchor)) ≤ longCap)
    (shortAtAnchor : commonFrequencyConductorB (upperSwitchSelbergLevel anchor)
      (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel anchor)) ≤ shortCap)
    (lengthAtAnchor : commonFrequencyHighLengthTerm anchor anchor shortMass ≤ lengthCap)
    (shortSqrtDecay : sqrt (shortCap + lengthCap * exp (-0.06 * (length - anchor))) ≤
      sqrt (shortCap + lengthCap) * exp (-extra * (length - anchor)))
    (decayCheck : ((2 + 1 / 200) * (19 / 80) + 0.002189 - 1 / 2) + growth - extra ≤ -decay) :
    commonFrequencyHighNormalizedPrice anchor shortMass longMass offset slope length ≤
      commonFrequencyHighFrozenPrice anchor mellinCap longCap shortCap lengthCap * exp (-decay * (length - anchor)) := by
  let normalization := (362 * (3 / 32)) * (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor))
  let ratio (x : ℝ) := (x / ((19 / 80) * x - 1.465)) ^ 2
  let exponent : ℝ := (2 + 1 / 200) * (19 / 80) + 0.002189 - 1 / 2
  let intercept : ℝ := 4 * (2 + 1 / 200)
  let distance := length - anchor
  let price := commonFrequencyHighMellinPrice shortMass longMass offset slope length
  let level := upperSwitchSelbergLevel length
  let harmonic := commonFrequencyHarmonicUpper level
  let count := sqrt (2 * 1.252 * commonFrequencyConductorA level harmonic *
    (commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length anchor shortMass))
  let frozenCount := sqrt (2 * 1.252 * longCap * (shortCap + lengthCap))
  have lower := anchorLower.trans ordered
  have distanceNonneg : 0 ≤ distance := sub_nonneg.mpr ordered
  have correctionNonneg := (upperSwitchEulerCorrection_bounds anchorLower).1
  have errorNonneg : 0 ≤ 1 - upperSwitchEulerError anchor := by linarith [upperSwitchEulerError_le anchorLower]
  have normalizationNonneg : 0 ≤ normalization := by unfold normalization; positivity
  have ratioLe : ratio length ≤ ratio anchor := by
    have anchorPositive : 0 < (19 / 80) * anchor - 1.465 := by linarith
    have lengthPositive : 0 < (19 / 80) * length - 1.465 := by linarith
    unfold ratio
    apply pow_le_pow_left₀ (div_nonneg (by linarith) lengthPositive.le)
      ((div_le_div_iff₀ lengthPositive anchorPositive).mpr (by nlinarith only [ordered])) 2
  have priceNonneg : 0 ≤ price := commonFrequency_highMellinPrice_nonneg lower offsetNonneg slopeNonneg
  have mellinCapNonneg : 0 ≤ mellinCap :=
    (commonFrequency_highMellinPrice_nonneg anchorLower offsetNonneg slopeNonneg).trans mellinAtAnchor
  have priceBound : price ≤ mellinCap * exp (growth * distance) :=
    (commonFrequency_high_mellinPrice_growth anchorLower ordered offsetNonneg slopeNonneg growthNonneg growthLarge).trans
      (mul_le_mul_of_nonneg_right mellinAtAnchor (exp_pos _).le)
  have constantBound := commonFrequency_high_constant_terms_le anchorLower ordered
  have longBound : commonFrequencyConductorA level harmonic ≤ longCap := constantBound.1.trans longAtAnchor
  have longCapNonneg := (commonFrequency_high_conductorA_nonneg length).trans longBound
  have shortBound : commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length anchor shortMass ≤
      shortCap + lengthCap * exp (-0.06 * distance) :=
    add_le_add (constantBound.2.trans shortAtAnchor)
      ((commonFrequency_high_lengthTerm_decay anchorLower ordered shortPositive).trans
        (mul_le_mul_of_nonneg_right lengthAtAnchor (exp_pos _).le))
  have harmonicNonneg : 0 ≤ harmonic := commonFrequency_high_harmonic_nonneg lower
  have levelPositive : 0 < level := exp_pos _
  have widthNonneg := commonFrequency_conductorLogWidth_nonneg lower
  have minimumPositive := commonFrequency_high_minimum_positive length
  have betaNonneg := commonFrequency_short_beta_nonneg anchorLower shortPositive
  have shortNonneg : 0 ≤ commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length anchor shortMass := by
    unfold commonFrequencyConductorB commonFrequencyHighLengthTerm commonFrequencyConductorLength commonFrequencyHighShortTop
    have := commonFrequency_high_conductorA_nonneg length
    positivity
  have countBound : count ≤ frozenCount * exp (-extra * distance) := by
    calc
      _ ≤ sqrt (2 * 1.252 * longCap * (shortCap + lengthCap * exp (-0.06 * distance))) :=
        sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left longBound (by norm_num)) shortBound shortNonneg (by positivity))
      _ = sqrt (2 * 1.252 * longCap) * sqrt (shortCap + lengthCap * exp (-0.06 * distance)) := by
        rw [sqrt_mul (by positivity)]
      _ ≤ sqrt (2 * 1.252 * longCap) * (sqrt (shortCap + lengthCap) * exp (-extra * distance)) :=
        mul_le_mul_of_nonneg_left shortSqrtDecay (sqrt_nonneg _)
      _ = _ := by
        unfold frozenCount
        rw [sqrt_mul (show (0 : ℝ) ≤ 2 * 1.252 * longCap by positivity)]
        ring
  have combined : ratio length * count * price ≤
      ratio anchor * (frozenCount * exp (-extra * distance)) * (mellinCap * exp (growth * distance)) :=
    mul_le_mul (mul_le_mul ratioLe countBound (sqrt_nonneg _) (sq_nonneg _)) priceBound priceNonneg (by positivity)
  have expBound : exp (-extra * distance) * exp (growth * distance) * exp (exponent * length - intercept) ≤
      exp (exponent * anchor - intercept) * exp (-decay * distance) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have scaled := mul_le_mul_of_nonneg_right decayCheck distanceNonneg
    change (exponent + growth - extra) * distance ≤ -decay * distance at scaled
    dsimp only [distance] at scaled ⊢
    nlinarith only [scaled]
  change normalization * ratio length * count * price * exp (exponent * length - intercept) ≤ _
  calc
    _ = normalization * (ratio length * count * price) * exp (exponent * length - intercept) := by ring
    _ ≤ normalization * (ratio anchor * (frozenCount * exp (-extra * distance)) *
        (mellinCap * exp (growth * distance))) * exp (exponent * length - intercept) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left combined normalizationNonneg) (exp_pos _).le
    _ = normalization * ratio anchor * frozenCount * mellinCap *
        (exp (-extra * distance) * exp (growth * distance) * exp (exponent * length - intercept)) := by ring
    _ ≤ normalization * ratio anchor * frozenCount * mellinCap *
        (exp (exponent * anchor - intercept) * exp (-decay * distance)) :=
      mul_le_mul_of_nonneg_left expBound (by positivity)
    _ = _ := by
      change _ = (normalization * ratio anchor * frozenCount * mellinCap * exp (exponent * anchor - intercept)) *
        exp (-decay * distance)
      ring

#print axioms commonFrequency_high_lengthTerm_decay
#print axioms commonFrequency_highPrice_decay
#print axioms commonFrequency_harmonicEndpointRatio_full_le_one

end

end ChenSections.MiddleRevised
