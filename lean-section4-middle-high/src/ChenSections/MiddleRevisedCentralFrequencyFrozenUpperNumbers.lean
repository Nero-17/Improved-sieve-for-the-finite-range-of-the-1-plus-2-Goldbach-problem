import ChenSections.MiddleRevisedCentralFrequencyFrozenUpper
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Real LowerRowProof SectionFour.Directed

noncomputable section

private def commonFrequencyUpperAreaEnclosure (anchor : ℚ) : Bound (commonFrequencyFrozenUpperArea (anchor : ℝ)) :=
  let left := (29 / 64) * anchor
  ((logRational (((7 / 12) * anchor + 1 / 80) / left)).add
    (Bound.exact ((1 / 5) / (2 * left) + (1 / 64) / (2 * (7 / 12))))).transport (by
      unfold commonFrequencyFrozenUpperArea commonFrequencyFrozenUpperLeft
      dsimp only [left]
      push_cast
      ring)

private def commonFrequencyUpperSlopeEnclosure (anchor : ℚ) : Bound (commonFrequencyFrozenUpperSlope (anchor : ℝ)) :=
  let left := (29 / 64) * anchor
  let area := commonFrequencyUpperAreaEnclosure anchor
  let linear : Bound (commonFrequencyFrozenUpperLinear (anchor : ℝ)) := (Bound.exact (2 / left)).transport (by
    dsimp [left, commonFrequencyFrozenUpperLinear, commonFrequencyFrozenUpperLeft]
    push_cast
    ring)
  let quadratic : Bound (commonFrequencyFrozenUpperQuadratic (anchor : ℝ)) :=
    (Bound.exact (2 / ((1 / 5) * left) + 2 / left ^ 2 + 2 / ((anchor / 64) * ((7 / 12) * anchor)))).transport (by
      dsimp [left, commonFrequencyFrozenUpperQuadratic, commonFrequencyFrozenUpperLeft]
      push_cast
      ring)
  let linearSquared := linear.mul linear
  ((maxBound (area.add (linearSquared.divPos area)) (quadratic.add (linearSquared.divPos quadratic))).divPos
    (Bound.exact 2)).transport (by unfold commonFrequencyFrozenUpperSlope threeDecayPoissonSlope; norm_num [pow_two])

private def commonFrequencyUpperFeesEnclosure (anchor : ℚ) :
    Bound (commonFrequencyTrivialZeroFee (commonFrequencyFrozenUpperArea (anchor : ℝ))
      (commonFrequencyFrozenUpperLeft (anchor : ℝ)) +
      commonFrequencyDeletedPrimeFee (commonFrequencyFrozenUpperLeft (anchor : ℝ)) (anchor : ℝ)) :=
  let left := (29 / 64) * anchor
  let area := commonFrequencyUpperAreaEnclosure anchor
  let exponential := expRational (-left / 2)
  let denominator := (Bound.exact 1).sub (expRational (-2 * left))
  let modulus := (Bound.exact (2 * anchor)).add (logRational 105)
  (((area.mul exponential).divPos denominator).add ((exponential.divPos (Bound.exact left)).mul modulus)).transport (by
    unfold commonFrequencyTrivialZeroFee commonFrequencyDeletedPrimeFee commonFrequencyFrozenUpperLeft
    dsimp only [left]
    push_cast
    ring)

private theorem commonFrequency_enclosure_le {value : ℝ} (enclosure : Bound value) (upper : ℚ)
    (valid : enclosure.valid = true) (rounded : enclosure.hi ≤ upper) : value ≤ (upper : ℝ) :=
  (enclosure.sound valid).2.trans (Rat.cast_le.mpr rounded)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_frozenUpperNumbers_ninety :
    commonFrequencyFrozenUpperCharge 90 le_rfl ≤ 0.14042 ∧ commonFrequencyFrozenUpperSlope 90 ≤ 0.1412 := by
  let fees := commonFrequencyUpperFeesEnclosure 90
  let slope := commonFrequencyUpperSlopeEnclosure 90
  have feeCap := commonFrequency_enclosure_le fees 0.0000001 (by decide +kernel) (by decide +kernel)
  have slopeCap := commonFrequency_enclosure_le slope 0.1412 (by decide +kernel) (by decide +kernel)
  constructor
  · unfold commonFrequencyFrozenUpperCharge
    norm_num at feeCap ⊢
    linarith only [feeCap, centralK_frozen_primePowerFee_le]
  · norm_num at slopeCap ⊢
    exact slopeCap

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem commonFrequency_frozenUpperNumbers_oneHundredFive :
    commonFrequencyFrozenUpperCharge 105 (by norm_num) ≤ 0.13985 ∧ commonFrequencyFrozenUpperSlope 105 ≤ 0.1375 := by
  let fees := commonFrequencyUpperFeesEnclosure 105
  let slope := commonFrequencyUpperSlopeEnclosure 105
  have feeCap := commonFrequency_enclosure_le fees 0.0000001 (by decide +kernel) (by decide +kernel)
  have slopeCap := commonFrequency_enclosure_le slope 0.1375 (by decide +kernel) (by decide +kernel)
  constructor
  · unfold commonFrequencyFrozenUpperCharge
    norm_num at feeCap ⊢
    linarith only [feeCap, centralK_frozen105_primePowerFee_le]
  · norm_num at slopeCap ⊢
    exact slopeCap

#print axioms commonFrequency_frozenUpperNumbers_ninety
#print axioms commonFrequency_frozenUpperNumbers_oneHundredFive

end

end ChenSections.MiddleRevised
