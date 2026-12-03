import ChenSections.MiddleRevisedCentralFrequencyFrozenColumns
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Real MeasureTheory LowerRowProof SectionFour.Directed Section4Spectrum

noncomputable section

private theorem enclose_le {value : ℝ} (enclosure : Bound value) (upper : ℚ)
    (valid : enclosure.valid = true) (rounded : enclosure.hi ≤ upper) : value ≤ (upper : ℝ) :=
  (enclosure.sound valid).2.trans (Rat.cast_le.mpr rounded)

private theorem le_enclose {value : ℝ} (enclosure : Bound value) (lower : ℚ)
    (valid : enclosure.valid = true) (rounded : lower ≤ enclosure.lo) : (lower : ℝ) ≤ value :=
  (Rat.cast_le.mpr rounded).trans (enclosure.sound valid).1

private def piEnclosure : Bound (π : ℝ) where
  lo := 3.1415
  hi := 3.1416
  valid := true
  sound _ := by
    have lower := pi_gt_d4.le
    have upper := pi_lt_d4.le
    norm_num at lower upper ⊢
    exact ⟨lower, upper⟩

private def shortAreaEnclosure (s : ℚ) (lower : 90 ≤ (s : ℝ)) :
    Bound (longWindowAreaCap (centralMWindow (s : ℝ) lower)) :=
  let first : ℚ := (3 / 32) * s
  let left : ℚ := first - 1 / 80
  let last : ℚ := (17 / 48) * s
  ((logRational (last / first)).add (Bound.exact ((1 / 80) / (2 * left) + 1 / (2 * last)))).transport (by
    unfold longWindowAreaCap centralMWindow
    dsimp [first, left, last]
    push_cast
    ring)

private def shortFirstDecayEnclosure (s : ℚ) (lower : 90 ≤ (s : ℝ)) :
    Bound (2 / (centralMWindow (s : ℝ) lower).first) :=
  (Bound.exact (2 / ((3 / 32) * s))).transport (by simp [centralMWindow])

private def shortSecondDecayEnclosure (s : ℚ) (lower : 90 ≤ (s : ℝ)) :
    Bound (longWindowSecondDecayCap (centralMWindow (s : ℝ) lower)) :=
  let first : ℚ := (3 / 32) * s
  let left : ℚ := first - 1 / 80
  let last : ℚ := (17 / 48) * s
  (Bound.exact (2 / ((1 / 80) * left) + 2 / first ^ 2 + 2 / last)).transport (by
    unfold longWindowSecondDecayCap centralMWindow
    dsimp [first, left, last]
    push_cast
    ring)

private def longAreaEnclosure (s : ℚ) : Bound (commonFrequencyFrozenLongArea (s : ℝ)) :=
  ((logRational (((7 / 12) * s + 1 / 80) / ((65 / 192) * s))).add
    (Bound.exact ((1 / 64) / (2 * (31 / 96)) + (1 / 64) / (2 * (7 / 12))))).transport (by
      unfold commonFrequencyFrozenLongArea
      push_cast
      ring)

private def longLinearEnclosure (s : ℚ) : Bound (commonFrequencyFrozenLongLinear (s : ℝ)) :=
  (Bound.exact (2 / ((65 / 192) * s))).transport (by simp [commonFrequencyFrozenLongLinear])

private def longQuadraticEnclosure (s : ℚ) : Bound (commonFrequencyFrozenLongQuadratic (s : ℝ)) :=
  (Bound.exact (2 / ((s / 64) * ((31 / 96) * s)) + 2 / (((65 / 192) * s) ^ 2) +
    2 / ((s / 64) * ((7 / 12) * s)))).transport (by
      unfold commonFrequencyFrozenLongQuadratic
      push_cast
      norm_num)

private def longSlopeEnclosure (s : ℚ) : Bound (commonFrequencyFrozenLongSlope (s : ℝ)) :=
  let area := longAreaEnclosure s
  let linear := longLinearEnclosure s
  let quadratic := longQuadraticEnclosure s
  let width := Bound.exact (7 / 10)
  let widthSquared := width.mul width
  let linearSquared := linear.mul linear
  ((maxBound ((area.mul widthSquared).add (linearSquared.divPos area))
    (quadratic.add ((linearSquared.mul widthSquared).divPos quadratic))).divPos (Bound.exact (7 / 5))).transport (by
      unfold commonFrequencyFrozenLongSlope threeDecayPoissonSlope
      norm_num [pow_two])

private def fixedCutoffFeesEnclosure {area : ℝ} (areaBound : Bound area) (left s : ℚ) :
    Bound (commonFrequencyTrivialZeroFee area (left : ℝ) + commonFrequencyDeletedPrimeFee (left : ℝ) (s : ℝ)) :=
  let exponential := expRational (-left / 2)
  let denominator := (Bound.exact 1).sub (expRational (-2 * left))
  let modulus := (Bound.exact (2 * s)).add (logRational 105)
  (((areaBound.mul exponential).divPos denominator).add
    ((exponential.divPos (Bound.exact left)).mul modulus)).transport (by
      unfold commonFrequencyTrivialZeroFee commonFrequencyDeletedPrimeFee
      push_cast
      norm_num)

private def shortMomentEnclosure {area linear quadratic : ℝ}
    (areaBound : Bound area) (linearBound : Bound linear) (quadraticBound : Bound quadratic) :
    Bound ((2 * linear + linear * log (area * quadratic / linear ^ 2)) / π) :=
  let ratio := (areaBound.mul quadraticBound).divPos (linearBound.mul linearBound)
  ((((Bound.exact 2).mul linearBound).add (linearBound.mul (logBound ratio))).divPos piEnclosure).transport (by
    simp only [Rat.cast_ofNat, pow_two])

private def shortLogChargeEnclosure {area linear quadratic : ℝ} (Cstar : ℚ)
    (areaBound : Bound area) (linearBound : Bound linear) (quadraticBound : Bound quadratic) :
    Bound ((Cstar : ℝ) + ((2 * linear + linear * log (area * quadratic / linear ^ 2)) / π) *
      (0.2 + log (4 + quadratic / linear)) + linear / π) :=
  let moment := shortMomentEnclosure areaBound linearBound quadraticBound
  let logHeight := logBound ((Bound.exact 4).add (quadraticBound.divPos linearBound))
  (((Bound.exact Cstar).add (moment.mul ((Bound.exact 0.2).add logHeight))).add
    (linearBound.divPos piEnclosure)).transport (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_frozenLongNumbers_ninety :
    commonFrequencyFrozenLongCharge 90 le_rfl ≤ 0.31493 ∧ commonFrequencyFrozenLongSlope 90 ≤ 0.209 := by
  let fees := fixedCutoffFeesEnclosure (longAreaEnclosure 90) 29.0625 90
  let slope := longSlopeEnclosure 90
  have feesUpper := enclose_le fees 0.000009 (by decide +kernel) (by decide +kernel)
  have slopeUpper := enclose_le slope 0.209 (by decide +kernel) (by decide +kernel)
  constructor
  · unfold commonFrequencyFrozenLongCharge
    norm_num at feesUpper ⊢
    linarith only [feesUpper, centralH_frozen_primePowerFee_le]
  · norm_num at slopeUpper ⊢
    exact slopeUpper

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_frozenLongNumbers_oneHundredFive :
    commonFrequencyFrozenLongCharge 105 (by norm_num) ≤ 0.31163 ∧ commonFrequencyFrozenLongSlope 105 ≤ 0.20756 := by
  let fees := fixedCutoffFeesEnclosure (longAreaEnclosure 105) 33.90625 105
  let slope := longSlopeEnclosure 105
  have feesUpper := enclose_le fees 0.000010 (by decide +kernel) (by decide +kernel)
  have slopeUpper := enclose_le slope 0.20756 (by decide +kernel) (by decide +kernel)
  constructor
  · unfold commonFrequencyFrozenLongCharge
    norm_num at feesUpper ⊢
    linarith only [feesUpper, centralH_frozen105_primePowerFee_le]
  · norm_num at slopeUpper ⊢
    exact slopeUpper

private theorem short_moments_of_numbers (window : Window) {Cstar mass charge : ℝ}
    (areaLower : 1 ≤ longWindowAreaCap window) (quadraticLower : 1 ≤ longWindowSecondDecayCap window)
    (linearSmall : (2 / window.first) ^ 2 ≤ 1)
    (massUpper : (2 * (2 / window.first) + (2 / window.first) *
      log (longWindowAreaCap window * longWindowSecondDecayCap window / (2 / window.first) ^ 2)) / π ≤ mass)
    (chargeUpper : Cstar + ((2 * (2 / window.first) + (2 / window.first) *
      log (longWindowAreaCap window * longWindowSecondDecayCap window / (2 / window.first) ^ 2)) / π) *
      (0.2 + log (4 + longWindowSecondDecayCap window / (2 / window.first))) + (2 / window.first) / π ≤ charge) :
    Integrable (longWindowTransformEnvelope window) ∧
      Integrable (fun x => longWindowTransformEnvelope window x * (0.2 + log (4 + |x|))) ∧
      poissonEnvelopeMass (longWindowTransformEnvelope window) ≤ mass ∧
      poissonEnvelopeCharge (longWindowTransformEnvelope window) 0 Cstar ≤ charge := by
  have separation : (2 / window.first) ^ 2 ≤ longWindowAreaCap window * longWindowSecondDecayCap window :=
    linearSmall.trans (by simpa only [one_mul] using mul_le_mul areaLower quadraticLower zero_le_one (by linarith))
  rw [longWindowTransformEnvelope_eq_threeBranch]
  obtain ⟨integrable, chargeIntegrable, exactMass, _, chargeBound⟩ := poissonThreeBranchEnvelope_integrals
    (zero_lt_one.trans_le areaLower) (div_pos (by norm_num) (window.positive.trans window.lower))
    (zero_lt_one.trans_le quadraticLower) separation Cstar
  rw [exactMass] at chargeBound
  exact ⟨integrable, chargeIntegrable, exactMass.trans_le massUpper, chargeBound.trans chargeUpper⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_frozenShortNumbers_ninety :
    let window := centralMWindow 90 le_rfl
    let envelope := longWindowTransformEnvelope window
    commonFrequencyFrozenShortCharge 90 le_rfl ≤ 1.29361 ∧
      Integrable envelope ∧ Integrable (fun x => envelope x * (0.2 + log (4 + |x|))) ∧
      poissonEnvelopeMass envelope ≤ 0.61304 ∧ poissonEnvelopeCharge envelope 0 1.29361 ≤ 4.212 := by
  let area := shortAreaEnclosure 90 (by norm_num)
  let linear := shortFirstDecayEnclosure 90 (by norm_num)
  let quadratic := shortSecondDecayEnclosure 90 (by norm_num)
  let fees := fixedCutoffFeesEnclosure area 8.425 90
  let moment := shortMomentEnclosure area linear quadratic
  let charge := shortLogChargeEnclosure 1.29361 area linear quadratic
  have feesUpper := enclose_le fees 0.34453 (by decide +kernel) (by decide +kernel)
  have areaLower := le_enclose area 1 (by decide +kernel) (by decide +kernel)
  have massUpper := enclose_le moment 0.61304 (by decide +kernel) (by decide +kernel)
  have chargeUpper := enclose_le charge 4.212 (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · unfold commonFrequencyFrozenShortCharge
    have power := centralM_frozen_primePowerFee_le
    norm_num [centralMWindow] at feesUpper power ⊢
    linarith only [feesUpper, power]
  · apply short_moments_of_numbers (centralMWindow 90 le_rfl)
    · simpa using areaLower
    · norm_num [centralMWindow, longWindowSecondDecayCap]
    · norm_num [centralMWindow]
    · simpa using massUpper
    · simpa using chargeUpper

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_frozenShortNumbers_oneHundredFive :
    let window := centralMWindow 105 (by norm_num)
    let envelope := longWindowTransformEnvelope window
    commonFrequencyFrozenShortCharge 105 (by norm_num) ≤ 1.045 ∧
      Integrable envelope ∧ Integrable (fun x => envelope x * (0.2 + log (4 + |x|))) ∧
      poissonEnvelopeMass envelope ≤ 0.53530 ∧ poissonEnvelopeCharge envelope 0 1.045 ≤ 3.592 := by
  let area := shortAreaEnclosure 105 (by norm_num)
  let linear := shortFirstDecayEnclosure 105 (by norm_num)
  let quadratic := shortSecondDecayEnclosure 105 (by norm_num)
  let fees := fixedCutoffFeesEnclosure area 9.83125 105
  let moment := shortMomentEnclosure area linear quadratic
  let charge := shortLogChargeEnclosure 1.045 area linear quadratic
  have feesUpper := enclose_le fees 0.16992 (by decide +kernel) (by decide +kernel)
  have areaLower := le_enclose area 1 (by decide +kernel) (by decide +kernel)
  have massUpper := enclose_le moment 0.53530 (by decide +kernel) (by decide +kernel)
  have chargeUpper := enclose_le charge 3.592 (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · unfold commonFrequencyFrozenShortCharge
    have power := centralM_frozen105_primePowerFee_le
    norm_num [centralMWindow] at feesUpper power ⊢
    linarith only [feesUpper, power]
  · apply short_moments_of_numbers (centralMWindow 105 (by norm_num))
    · simpa using areaLower
    · norm_num [centralMWindow, longWindowSecondDecayCap]
    · norm_num [centralMWindow]
    · simpa using massUpper
    · simpa using chargeUpper

#print axioms commonFrequency_frozenLongNumbers_ninety
#print axioms commonFrequency_frozenLongNumbers_oneHundredFive
#print axioms commonFrequency_frozenShortNumbers_ninety
#print axioms commonFrequency_frozenShortNumbers_oneHundredFive

end

end ChenSections.MiddleRevised
