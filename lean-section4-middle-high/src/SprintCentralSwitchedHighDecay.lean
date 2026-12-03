import ChenSections.MiddleRevisedCentralFrequencyHighAnchorNumbers
import ChenSections.MiddleRevisedCentralFrequencyHighDecay

namespace ChenSections.MiddleRevised

open Real
open private affine_le_exponential from ChenSections.MiddleRevisedCentralFrequencyLowPrice
open private commonFrequency_high_harmonic_nonneg commonFrequency_high_width_formula
  commonFrequency_high_log105_lower commonFrequency_high_minimum_positive commonFrequency_high_minimum_split
  commonFrequency_high_quotient_decreasing commonFrequency_high_level_split commonFrequency_high_moment_formula
  from ChenSections.MiddleRevisedCentralFrequencyHighDecay

noncomputable section

private theorem centralSwitched_harmonic_growth {anchor length : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) :
    commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) ≤
      commonFrequencyHarmonicUpper (upperSwitchSelbergLevel anchor) * exp (0.01193 * (length - anchor)) := by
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
  have rateLower : slope ≤ 0.01193 * harmonic := by
    unfold slope
    linarith only [anchorLower, harmonicLower]
  exact affineBound.trans (affine_le_exponential (by linarith only [anchorLower, harmonicLower])
    (sub_nonneg.mpr ordered) rateLower)

private theorem centralSwitched_high_width_growth {anchor length : ℝ} (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ length) :
    commonFrequencyConductorLogWidth length ≤
      commonFrequencyConductorLogWidth anchor * exp (0.0159 * (length - anchor)) := by
  have widthLower : 8.19 ≤ commonFrequencyConductorLogWidth anchor := by
    rw [commonFrequency_high_width_formula]
    have charge := log_le_sub_one_of_pos (show 0 < (4 / 5 : ℝ) by norm_num)
    linarith only [anchorLower, commonFrequency_high_log105_lower, charge]
  have slope : (83 / 640 : ℝ) ≤ 0.0159 * commonFrequencyConductorLogWidth anchor := by linarith
  have delta : 0 ≤ length - anchor := sub_nonneg.mpr ordered
  have multiplier := mul_le_mul_of_nonneg_left (add_one_le_exp (0.0159 * (length - anchor)))
    (show 0 ≤ commonFrequencyConductorLogWidth anchor by linarith)
  have affine : commonFrequencyConductorLogWidth length = commonFrequencyConductorLogWidth anchor +
      (83 / 640) * (length - anchor) := by simp only [commonFrequency_high_width_formula]; ring
  rw [affine]
  nlinarith only [mul_le_mul_of_nonneg_right slope delta, multiplier]

private theorem centralSwitched_high_lengthTerm_decay {anchor length shortMass : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) (shortPositive : 0 < shortMass) :
    commonFrequencyHighLengthTerm length anchor shortMass ≤
      commonFrequencyHighLengthTerm anchor anchor shortMass * exp (-0.069 * (length - anchor)) := by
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
    distanceNonneg (by norm_num : (0.01193 : ℝ) ≤ 69 / 640)
      (centralSwitched_harmonic_growth anchorLower ordered) commonFrequency_high_minimum_split
  have harmonicCubed : harmonic length ^ 3 ≤ harmonic anchor ^ 3 * exp (0.03579 * distance) := by
    refine (pow_le_pow_left₀ harmonicNonneg (centralSwitched_harmonic_growth anchorLower ordered) 3).trans_eq ?_
    rw [mul_pow, show (exp (0.01193 * distance)) ^ 3 = exp (0.03579 * distance) by
      rw [pow_succ, pow_two, ← exp_add, ← exp_add]
      congr 1
      ring]
  have linear : 0.237 * width length + 1100 * harmonic length / minimum length ≤
      (0.237 * width anchor + 1100 * harmonic anchor / minimum anchor) * exp (0.0159 * distance) := by
    rw [add_mul, mul_div_assoc, mul_div_assoc]
    apply add_le_add
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (centralSwitched_high_width_growth anchorLower ordered) (by norm_num)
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
  have rate : exp (0.03579 * distance) * exp (((17 / 48) - 2 * (19 / 80)) * distance) * exp (0.0159 * distance) ≤
      exp (-0.069 * distance) := by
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
    _ ≤ (17 / 225) * (exp (1 / 6) * (harmonic anchor ^ 3 * exp (0.03579 * distance)) *
        (shortTop length * beta / (2 * level length ^ 2)) *
        ((0.237 * width anchor + 1100 * harmonic anchor / minimum anchor) * exp (0.0159 * distance))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left harmonicCubed (exp_pos _).le) (termNonneg length)) linear leftNonneg
        (mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (pow_nonneg harmonicAnchorNonneg _) (exp_pos _).le))
          (termNonneg length))) (by norm_num)
    _ = commonFrequencyHighLengthTerm anchor anchor shortMass *
        (exp (0.03579 * distance) * exp (((17 / 48) - 2 * (19 / 80)) * distance) * exp (0.0159 * distance)) := by
      rw [topRatio]
      change _ = ((17 / 225) * (exp (1 / 6) * harmonic anchor ^ 3 *
        (shortTop anchor * beta / (2 * level anchor ^ 2)) *
        (0.237 * width anchor + 1100 * harmonic anchor / minimum anchor))) * _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rate frozenNonneg

private theorem centralSwitched_mellin_affine_le {length : ℝ} (lower : 90 ≤ length) :
    commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 length ≤
      0.689459 * (1 + 0.010 * (length - 90)) := by
  let scale := (0.25457 / 4 : ℝ) * sqrt (1.33471 * 0.31306)
  let anchor := 2.173 + 0.3502 * commonFrequencyHighLogMoment 90
  have logLower : (2 : ℝ) ≤ log 9.44 := by
    apply (le_log_iff_exp_le (by norm_num)).mpr
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    have bound : exp (1 : ℝ) ≤ 2.72 := by linarith only [exp_one_lt_d9]
    exact (mul_le_mul bound bound (exp_pos _).le (by norm_num)).trans (by norm_num)
  have baseLower : (0.3502 : ℝ) * (19 / 40) ≤ 0.010 * anchor := by
    unfold anchor
    rw [commonFrequency_high_moment_formula]
    linarith only [logLower, commonFrequency_high_log105_lower]
  have offsetNonnegative := sub_nonneg.mpr lower
  have affine : 2.173 + 0.3502 * commonFrequencyHighLogMoment length =
      anchor + ((0.3502 : ℝ) * (19 / 40)) * (length - 90) := by
    unfold anchor
    simp only [commonFrequency_high_moment_formula]
    ring
  calc
    _ = scale * (anchor + (0.3502 * (19 / 40)) * (length - 90)) := by
      unfold scale commonFrequencyHighMellinPrice
      rw [affine]
    _ ≤ scale * (anchor * (1 + 0.010 * (length - 90))) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
      nlinarith only [mul_le_mul_of_nonneg_right baseLower offsetNonnegative]
    _ = commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 90 *
        (1 + 0.010 * (length - 90)) := by unfold scale anchor commonFrequencyHighMellinPrice; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right commonFrequency_high_mellinAnchor_ninety_le (by positivity)

/-- The uncompressed R012 high price with the actual frozen conductor dimensions. -/
theorem centralSwitched_high_rawPrice_le {length : ℝ} (lower : 90 ≤ length) :
    let offset := length - 90
    commonFrequencyHighNormalizedPrice 90 1.33471 0.31306 2.173 0.3502 length ≤
      0.006765 * (1 + 0.010 * offset) * ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2 *
        sqrt ((1 + 1.43 / exp (0.069 * offset)) / 2.43) / exp (0.0216 * offset) := by
  intro offset
  let level := upperSwitchSelbergLevel length
  let harmonic := commonFrequencyHarmonicUpper level
  let normalization := (362 * (3 / 32)) * (upperSwitchEulerCorrection 90 / (1 - upperSwitchEulerError 90))
  let count := sqrt (2 * 1.252 * commonFrequencyConductorA level harmonic *
    (commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length 90 1.33471))
  let frozenCount := sqrt (2 * 1.252 * 0.24651 * (0.05915 + 0.08561))
  let exponent : ℝ := (2 + 1 / 200) * (19 / 80) + 0.002189 - 1 / 2
  let intercept : ℝ := 4 * (2 + 1 / 200)
  let quotient (x : ℝ) := (x / ((19 / 80) * x - 1.465)) ^ 2
  let ratio := ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2
  let extra := exp (-0.069 * offset)
  let mix := sqrt ((1 + 1.43 * extra) / 2.43)
  have offsetNonnegative : 0 ≤ offset := sub_nonneg.mpr lower
  have exponentialAtMostOne : extra ≤ 1 := exp_le_one_iff.mpr (by linarith only [offsetNonnegative])
  have exponentialPositive : 0 < extra := exp_pos _
  have countNonnegative : 0 ≤ count := sqrt_nonneg _
  have harmonicNonnegative : 0 ≤ harmonic := commonFrequency_high_harmonic_nonneg lower
  have levelPositive : 0 < level := exp_pos _
  have minimumPositive := commonFrequency_high_minimum_positive length
  have widthNonnegative := commonFrequency_conductorLogWidth_nonneg lower
  have betaNonnegative := commonFrequency_short_beta_nonneg le_rfl (by norm_num : (0 : ℝ) < 1.33471)
  have shortNonnegative : 0 ≤ commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length 90 1.33471 := by
    unfold commonFrequencyConductorB commonFrequencyHighLengthTerm commonFrequencyConductorLength commonFrequencyHighShortTop
    have := commonFrequency_high_conductorA_nonneg length
    positivity
  have constants := commonFrequency_high_constant_terms_le (by norm_num : (90 : ℝ) ≤ 90) lower
  have longBound := constants.1.trans commonFrequency_highAnchors_ninety.1
  have shortBound : commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length 90 1.33471 ≤
      0.05915 + 0.08561 * extra :=
    add_le_add (constants.2.trans commonFrequency_highAnchors_ninety.2.1)
      ((centralSwitched_high_lengthTerm_decay le_rfl lower (by norm_num : (0 : ℝ) < 1.33471)).trans
        (mul_le_mul_of_nonneg_right commonFrequency_highAnchors_ninety.2.2 exponentialPositive.le))
  have mixBound : 0.05915 + 0.08561 * extra ≤ (0.05915 + 0.08561) * ((1 + 1.43 * extra) / 2.43) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2.43)).mpr
    change (0.05915 + 0.08561 * extra) * 2.43 ≤
      (0.05915 + 0.08561) * (1 + 1.43 * extra)
    nlinarith only [exponentialAtMostOne]
  have countBound : count ≤ frozenCount * mix := by
    calc
      _ ≤ sqrt (2 * 1.252 * 0.24651 * (0.05915 + 0.08561 * extra)) :=
        sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left longBound (by norm_num)) shortBound shortNonnegative (by norm_num))
      _ ≤ sqrt ((2 * 1.252 * 0.24651 * (0.05915 + 0.08561)) * ((1 + 1.43 * extra) / 2.43)) := by
        apply sqrt_le_sqrt
        calc
          _ ≤ (2 * 1.252 * 0.24651) * ((0.05915 + 0.08561) * ((1 + 1.43 * extra) / 2.43)) :=
            mul_le_mul_of_nonneg_left mixBound (by norm_num)
          _ = _ := by ring
      _ = _ := by
        unfold frozenCount mix
        rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 * 1.252 * 0.24651 * (0.05915 + 0.08561))]
  have currentDenominator : 0 < (19 / 80 : ℝ) * length - 1.465 := by linarith only [lower]
  have ratioBound : quotient length ≤ quotient 90 * ratio := by
    unfold quotient ratio
    rw [← mul_pow]
    apply pow_le_pow_left₀ (div_nonneg (by linarith only [lower]) currentDenominator.le) _ 2
    have ratioDenominator : 0 < 1 + 0.0119 * offset := by positivity
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ currentDenominator ratioDenominator).mpr
    have offsetEq : length = 90 + offset := by unfold offset; ring
    rw [offsetEq]
    nlinarith only [offsetNonnegative, sq_nonneg offset]
  have mellin := centralSwitched_mellin_affine_le lower
  have mellinNonnegative : 0 ≤ commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 length :=
    commonFrequency_highMellinPrice_nonneg lower (by norm_num : (0 : ℝ) ≤ 2.173) (by norm_num : (0 : ℝ) ≤ 0.3502)
  have normalizationNonnegative : 0 ≤ normalization := by
    have errorNonnegative : 0 ≤ 1 - upperSwitchEulerError 90 := by
      linarith only [upperSwitchEulerError_le (le_refl (90 : ℝ))]
    unfold normalization
    positivity [(upperSwitchEulerCorrection_bounds (le_refl (90 : ℝ))).1]
  have exponentBound :
      exp (exponent * length - intercept) ≤ exp (exponent * 90 - intercept) / exp (0.0216 * offset) := by
    rw [← exp_sub]
    apply exp_le_exp.mpr
    have exponentUpper : exponent ≤ -0.0216 := by norm_num [exponent]
    have comparison := mul_le_mul_of_nonneg_right exponentUpper offsetNonnegative
    dsimp only [offset] at comparison ⊢
    nlinarith only [comparison]
  have leadingNonnegative : 0 ≤ quotient 90 * ratio * (frozenCount * mix) := by
    unfold quotient ratio frozenCount mix
    positivity
  have priced := mul_le_mul (mul_le_mul ratioBound countBound countNonnegative (by
    unfold quotient ratio; positivity)) mellin mellinNonnegative leadingNonnegative
  change normalization * quotient length * count *
    commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 length * exp (exponent * length - intercept) ≤ _
  calc
    _ = normalization * (quotient length * count *
        commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 length) *
        exp (exponent * length - intercept) := by ring
    _ ≤ normalization * (quotient 90 * ratio * (frozenCount * mix) * (0.689459 * (1 + 0.010 * offset))) *
        (exp (exponent * 90 - intercept) / exp (0.0216 * offset)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left priced normalizationNonnegative) exponentBound (exp_pos _).le
      exact mul_nonneg normalizationNonnegative (mul_nonneg leadingNonnegative (by positivity))
    _ = commonFrequencyHighFrozenPrice 90 0.689459 0.24651 0.05915 0.08561 *
        ((1 + 0.010 * offset) * ratio * mix / exp (0.0216 * offset)) := by
      unfold commonFrequencyHighFrozenPrice commonFrequencyHighPriceAt normalization quotient frozenCount exponent intercept
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 0.006765 * ((1 + 0.010 * offset) * ratio * mix / exp (0.0216 * offset)) :=
      mul_le_mul_of_nonneg_right (commonFrequency_highFrozenPrice_ninety_le.trans (by norm_num))
        (by unfold ratio mix; positivity)
    _ = _ := by
      unfold ratio mix extra
      rw [show -0.069 * offset = -(0.069 * offset) by ring, exp_neg, div_eq_mul_inv 1.43]
      ring

#print axioms centralSwitched_high_rawPrice_le

end

end ChenSections.MiddleRevised



