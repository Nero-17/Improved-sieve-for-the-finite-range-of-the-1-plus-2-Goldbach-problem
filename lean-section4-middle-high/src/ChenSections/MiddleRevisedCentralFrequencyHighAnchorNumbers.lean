import ChenSections.MiddleRevisedCentralFrequencyHighPrice
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Real LowerRowProof SectionFour.Directed

noncomputable section

private theorem highAnchorUpper {value : ℝ} (enclosure : Bound value) (cap : ℚ)
    (valid : enclosure.valid = true) (comparison : enclosure.hi ≤ cap) : value ≤ (cap : ℝ) :=
  (enclosure.sound valid).2.trans (Rat.cast_le.mpr comparison)

private def highAnchorLevel (anchor : ℚ) : Bound (upperSwitchSelbergLevel (anchor : ℝ)) :=
  (expRational ((19 / 80) * anchor - 4)).transport (by
    unfold upperSwitchSelbergLevel
    push_cast
    rfl)

private def highAnchorHarmonic (anchor : ℚ) :
    Bound (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel (anchor : ℝ))) :=
  ((Bound.exact ((8 / 35) * ((19 / 80) * anchor - 4 + 2.547))).add
    ((Bound.exact 106).divPos ((Bound.exact 35).mul (highAnchorLevel anchor)))).transport (by
      unfold commonFrequencyHarmonicUpper upperSwitchSelbergLevel
      rw [log_exp]
      push_cast
      rfl)

private def highAnchorA (anchor : ℚ) :
    Bound (commonFrequencyConductorA (upperSwitchSelbergLevel (anchor : ℝ))
      (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel (anchor : ℝ)))) :=
  let harmonic := highAnchorHarmonic anchor
  ((expTimes (0.237 * 1.032) (1 / 198)).add
    (((expTimes 1100 (1 / 18)).mul (harmonic.mul harmonic)).divPos (highAnchorLevel anchor))).transport (by
      unfold commonFrequencyConductorA
      push_cast
      ring)

private def highAnchorB (anchor : ℚ) :
    Bound (commonFrequencyConductorB (upperSwitchSelbergLevel (anchor : ℝ))
      (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel (anchor : ℝ)))) :=
  let harmonic := highAnchorHarmonic anchor
  (((Bound.exact 0.237).mul (highAnchorA anchor)).add
    (((expTimes 1100 (1 / 9)).mul (harmonic.mul harmonic)).divPos (highAnchorLevel anchor))).transport (by
      unfold commonFrequencyConductorB
      push_cast
      ring)

private def highAnchorMinimum (anchor : ℚ) :
    Bound (commonFrequencyMinimumConductor (anchor : ℝ)) :=
  ((expTimes (4 / 5) ((1 - 3 / 32) / 4 * anchor)).divPos
    (sqrtBound ((Bound.exact 105).mul (highAnchorLevel anchor)))).transport (by
      unfold commonFrequencyMinimumConductor commonFrequencyCut
      push_cast
      rfl)

private def highAnchorBeta (anchor shortMass : ℚ) :
    Bound (commonFrequencyShortBeta (anchor : ℝ) (shortMass : ℝ)) :=
  (Bound.exact (min 1 ((4 * (1 + 1.5 / (3 / 32 * anchor - 1 / 80)) /
    ((1 - 2 / (3 / 32 * anchor - 1 / 80)) * ((1 - 2 * (31 / 96)) * anchor))) / shortMass))).transport (by
      unfold commonFrequencyShortBeta commonFrequencyShortCompanionCoefficient
      push_cast
      rfl)

private def highAnchorLength (anchor shortMass : ℚ) :
    Bound (commonFrequencyHighLengthTerm (anchor : ℝ) (anchor : ℝ) (shortMass : ℝ)) :=
  let level := highAnchorLevel anchor
  let harmonic := highAnchorHarmonic anchor
  let minimum := highAnchorMinimum anchor
  let logWidth := logBound (roundAt (level.divPos minimum) 22)
  let numerator := (expRational ((1 - 2 * (31 / 96)) * anchor)).mul (highAnchorBeta anchor shortMass)
  let denominator := (Bound.exact 2).mul (level.mul level)
  let window := ((Bound.exact 0.237).mul logWidth).add (((Bound.exact 1100).mul harmonic).divPos minimum)
  ((((expTimes (17 / 225) (1 / 6)).mul ((harmonic.mul harmonic).mul harmonic)).mul
    (numerator.divPos denominator)).mul window).transport (by
      unfold commonFrequencyHighLengthTerm commonFrequencyConductorLength commonFrequencyHighShortTop
        commonFrequencyConductorLogWidth
      push_cast
      ring)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_highAnchors_ninety :
    commonFrequencyConductorA (upperSwitchSelbergLevel 90)
        (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel 90)) ≤ 0.24651 ∧
    commonFrequencyConductorB (upperSwitchSelbergLevel 90)
        (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel 90)) ≤ 0.05915 ∧
    commonFrequencyHighLengthTerm 90 90 1.33471 ≤ 0.08561 := by
  have long := highAnchorUpper (highAnchorA 90) 0.24651 (by decide +kernel) (by decide +kernel)
  have short := highAnchorUpper (highAnchorB 90) 0.05915 (by decide +kernel) (by decide +kernel)
  have length := highAnchorUpper (highAnchorLength 90 1.33471) 0.08561
    (by decide +kernel) (by decide +kernel)
  norm_num at long short length ⊢
  exact ⟨long, short, length⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_highAnchors_oneHundredFive :
    commonFrequencyConductorA (upperSwitchSelbergLevel 105)
        (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel 105)) ≤ 0.24585 ∧
    commonFrequencyConductorB (upperSwitchSelbergLevel 105)
        (commonFrequencyHarmonicUpper (upperSwitchSelbergLevel 105)) ≤ 0.05830 ∧
    commonFrequencyHighLengthTerm 105 105 1.33217 ≤ 0.01883 := by
  have long := highAnchorUpper (highAnchorA 105) 0.24585 (by decide +kernel) (by decide +kernel)
  have short := highAnchorUpper (highAnchorB 105) 0.05830 (by decide +kernel) (by decide +kernel)
  have length := highAnchorUpper (highAnchorLength 105 1.33217) 0.01883
    (by decide +kernel) (by decide +kernel)
  norm_num at long short length ⊢
  exact ⟨long, short, length⟩

private def highAnchorMellin (anchor shortMass longMass offset slope : ℚ) :
    Bound ((0.25457 / 4) * sqrt ((shortMass : ℝ) * (longMass : ℝ)) *
      ((offset : ℝ) + (slope : ℝ) * commonFrequencyHighLogMoment (anchor : ℝ))) :=
  let moment := ((logRational 105).add (Bound.exact (2 * ((19 / 80) * anchor - 4)))).add (logRational 9.44)
  ((((Bound.exact (0.25457 / 4)).mul (sqrtAt (shortMass * longMass))).mul
    ((Bound.exact offset).add ((Bound.exact slope).mul moment)))).transport (by
      unfold commonFrequencyHighLogMoment upperSwitchSelbergLevel
      rw [log_mul (by norm_num : (105 : ℝ) ≠ 0) (pow_ne_zero 2 (exp_pos _).ne'), log_pow, log_exp]
      push_cast
      rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_high_mellinAnchor_ninety_le :
    (0.25457 / 4) * sqrt (1.33471 * 0.31306) * (2.173 + 0.3502 * commonFrequencyHighLogMoment 90) ≤
      0.689459 := by
  have cap := highAnchorUpper (highAnchorMellin 90 1.33471 0.31306 2.173 0.3502) 0.689459
    (by decide +kernel) (by decide +kernel)
  norm_num at cap ⊢
  exact cap

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_high_mellinAnchor_oneHundredFive_le :
    (0.25457 / 4) * sqrt (1.33217 * 0.31234) * (2.154 + 0.34506 * commonFrequencyHighLogMoment 105) ≤
      0.779382 := by
  have cap := highAnchorUpper (highAnchorMellin 105 1.33217 0.31234 2.154 0.34506) 0.779382
    (by decide +kernel) (by decide +kernel)
  norm_num at cap ⊢
  exact cap

private def highAnchorExp {value : ℝ} (enclosure : Bound value) : Bound (exp value) :=
  let rounded := roundAt enclosure 22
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

private def highAnchorEuler (anchor : ℚ) :
    Bound (upperSwitchEulerCorrection (anchor : ℝ) / (1 - upperSwitchEulerError (anchor : ℝ))) :=
  let exponent : ℚ := (3 / 32) * anchor
  let physicalGate := expRational exponent
  let softenedGate := expRational (exponent - 1 / 80)
  let numerator := highAnchorExp (((Bound.exact (3 / 32)).mul (physicalGate.sub (Bound.exact 2))).invPos)
  let denominator := (Bound.exact 1).sub ((softenedGate.sub (Bound.exact 2)).invPos)
  let correction := numerator.divPos (denominator.mul denominator)
  let discrepancy := maxBound (expTimes (2 / exponent) (-exponent / 2)) (Bound.exact 0.000222)
  (correction.divPos ((Bound.exact 1).sub discrepancy)).transport (by
    unfold upperSwitchEulerCorrection upperSwitchEulerError
    dsimp [exponent]
    push_cast
    rw [pow_two (1 - 1 / (exp ((3 / 32) * (anchor : ℝ) - 1 / 80) - 2))]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring)

private def highFrozenPriceEnclosure (anchor mellin long short length : ℚ) :
    Bound (commonFrequencyHighFrozenPrice (anchor : ℝ) (mellin : ℝ)
      (long : ℝ) (short : ℝ) (length : ℝ)) :=
  let ratio := Bound.exact ((anchor / ((19 / 80) * anchor - 1.465)) ^ 2)
  let root := sqrtAt (2 * 1.252 * long * (short + length))
  let exponential := expRational (((2 + 1 / 200) * (19 / 80) + 0.002189 - 1 / 2) * anchor -
    4 * (2 + 1 / 200))
  (((((Bound.exact (362 * (3 / 32))).mul (highAnchorEuler anchor)).mul ratio).mul root).mul
    ((Bound.exact mellin).mul exponential)).transport (by
      unfold commonFrequencyHighFrozenPrice commonFrequencyHighPriceAt
      push_cast
      ring)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_highFrozenPrice_ninety_le :
    commonFrequencyHighFrozenPrice 90 0.689459 0.24651 0.05915 0.08561 ≤ 0.006764049 := by
  have cap := highAnchorUpper (highFrozenPriceEnclosure 90 0.689459 0.24651 0.05915 0.08561) 0.006764049
    (by decide +kernel) (by decide +kernel)
  norm_num at cap ⊢
  exact cap

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem commonFrequency_highFrozenPrice_oneHundredFive_le :
    commonFrequencyHighFrozenPrice 105 0.779382 0.24585 0.05830 0.01883 ≤ 0.003930863 := by
  have cap := highAnchorUpper (highFrozenPriceEnclosure 105 0.779382 0.24585 0.05830 0.01883) 0.003930863
    (by decide +kernel) (by decide +kernel)
  norm_num at cap ⊢
  exact cap

#print axioms commonFrequency_highAnchors_ninety
#print axioms commonFrequency_highAnchors_oneHundredFive
#print axioms commonFrequency_high_mellinAnchor_ninety_le
#print axioms commonFrequency_high_mellinAnchor_oneHundredFive_le
#print axioms commonFrequency_highFrozenPrice_ninety_le
#print axioms commonFrequency_highFrozenPrice_oneHundredFive_le

end

end ChenSections.MiddleRevised
