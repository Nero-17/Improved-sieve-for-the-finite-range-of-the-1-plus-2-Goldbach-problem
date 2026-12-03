import PilotPoissonWindow
import ChenSections.SectionFour.Directed
import Mathlib.Analysis.Real.Pi.Bounds

namespace UnifiedSievePilot

open ChenSections.MiddleRevised ChenSections.Section4Spectrum ChenSections.LowerRowProof
open ChenSections.SectionFour Finset Real Zeta23 Zeta23.ThmE MeasureTheory

noncomputable section

private def maxBound {x y : ℝ} (first : Bound x) (second : Bound y) : Bound (max x y) where
  lo := max first.lo second.lo
  hi := max first.hi second.hi
  valid := first.valid && second.valid
  sound valid := by
    obtain ⟨hfirst, hsecond⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨lowerFirst, upperFirst⟩ := first.sound hfirst
    obtain ⟨lowerSecond, upperSecond⟩ := second.sound hsecond
    push_cast
    exact ⟨max_le_max lowerFirst lowerSecond, max_le_max upperFirst upperSecond⟩

private def exponentialBound {x : ℝ} (input : Bound x) : Bound (exp x) where
  lo := (Directed.expRational input.lo).lo
  hi := (Directed.expRational input.hi).hi
  valid := input.valid && (Directed.expRational input.lo).valid && (Directed.expRational input.hi).valid
  sound valid := by
    obtain ⟨head, upperValid⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨inputValid, lowerValid⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨lower, upper⟩ := input.sound inputValid
    exact ⟨((Directed.expRational input.lo).sound lowerValid).1.trans (Real.exp_le_exp.mpr lower),
      (Real.exp_le_exp.mpr upper).trans ((Directed.expRational input.hi).sound upperValid).2⟩

private def sumBounds {f : ℕ → ℝ} (term : (i : ℕ) → Bound (f i)) :
    (n : ℕ) → Bound (∑ i ∈ range n, f i)
  | 0 => (Bound.exact 0).transport (by simp)
  | n + 1 => ((sumBounds term n).add (term n)).round.transport (by rw [sum_range_succ])

private def piBound : Bound Real.pi where
  lo := 3.14159
  hi := 3.14160
  valid := true
  sound _ := by
    norm_num
    exact ⟨by linarith only [Real.pi_gt_d6], by linarith only [Real.pi_lt_d4]⟩

private def anchorWindow (upperBand : Bool) : Window :=
  pilotPoissonWindow 46.43 upperBand (by norm_num)

private def leftBound (upperBand : Bool) : Bound (anchorWindow upperBand).left :=
  (Bound.exact (31 / 96 * 46.43)).transport (by
    norm_num [anchorWindow, pilotPoissonWindow])

private def firstBound (upperBand : Bool) : Bound (anchorWindow upperBand).first :=
  (Bound.exact (65 / 192 * 46.43)).transport (by
    norm_num [anchorWindow, pilotPoissonWindow])

private def lastBound (upperBand : Bool) : Bound (anchorWindow upperBand).last :=
  (Bound.exact ((1 - (if upperBand then 77 / 288 else 3 / 32) - 31 / 96) * 46.43)).transport
    (by cases upperBand <;> norm_num [anchorWindow, pilotPoissonWindow, pilotPoissonBandStart])

private def rightBound (upperBand : Bool) : Bound (anchorWindow upperBand).right :=
  ((lastBound upperBand).add (Bound.exact 1)).transport (by rfl)

private def areaBound (upperBand : Bool) : Bound (longWindowAreaCap (anchorWindow upperBand)) :=
  let left := leftBound upperBand
  let first := firstBound upperBand
  let last := lastBound upperBand
  let right := rightBound upperBand
  let two := (Bound.exact 2 : Bound ((2 : ℚ) : ℝ)).transport (by norm_num : ((2 : ℚ) : ℝ) = 2)
  (((Directed.logBound (last.divPos first)).round.add ((first.sub left).divPos (two.mul left))).add
    ((right.sub last).divPos (two.mul last))).round

private def linearBound (upperBand : Bool) : Bound (2 / (anchorWindow upperBand).first) :=
  ((Bound.exact 2).divPos (firstBound upperBand)).round.transport (by norm_num)

private def decayBound (upperBand : Bool) : Bound (r009FrozenPoissonDecay (anchorWindow upperBand)) :=
  let left := leftBound upperBand
  let first := firstBound upperBand
  let last := lastBound upperBand
  let right := rightBound upperBand
  let two := (Bound.exact 2 : Bound ((2 : ℚ) : ℝ)).transport (by norm_num : ((2 : ℚ) : ℝ) = 2)
  ((((two.divPos ((first.sub left).mul left)).add (two.divPos (first.mul first))).add
    (two.divPos ((right.sub last).mul last))).add (two.divPos (last.mul last))).round.transport
      (by simp [r009FrozenPoissonDecay, longWindowSecondDecayCap, pow_two])

private def slopeBound (upperBand : Bool) :
    Bound (threeDecayPoissonSlope (longWindowAreaCap (anchorWindow upperBand))
      (2 / (anchorWindow upperBand).first) (r009FrozenPoissonDecay (anchorWindow upperBand)) (5 / 4)) :=
  let area := areaBound upperBand
  let linear := linearBound upperBand
  let decay := decayBound upperBand
  let linearSquared := linear.mul linear
  (maxBound
    ((area.mul (Bound.exact ((5 / 4)^2))).add (linearSquared.divPos area))
    (decay.add ((linearSquared.mul (Bound.exact ((5 / 4)^2))).divPos decay))).divPos
      (Bound.exact (2 * (5 / 4))) |>.round.transport
        (by norm_num [threeDecayPoissonSlope, pow_two])

private def endpointBound (coefficient : ℚ) {point : ℝ} (pointBound : Bound point) :
    Bound (ChenSections.Section4Windows.endpointError coefficient point) :=
  let firstExponent := (pointBound.neg.divPos (Bound.exact 4)).round
  let secondExponent := (pointBound.neg.divPos (Bound.exact 2)).round
  (((Bound.exact coefficient).mul (exponentialBound firstExponent)).add
    ((Bound.exact 0.36).mul (exponentialBound secondExponent))).divPos pointBound
      |>.round.transport (by simp [ChenSections.Section4Windows.endpointError])

private def degreeBound {left : ℝ} (leftBound : Bound left) (index : ℕ) :
    Bound (exponentFee left (index + 3)) :=
  let degree : Bound ((index + 3 : ℕ) : ℝ) :=
    (Bound.exact ((index + 3 : ℕ) : ℚ)).transport (by push_cast; rfl)
  let half : Bound (((index + 3 : ℕ) : ℝ) / 2) :=
    (degree.divPos (Bound.exact 2)).transport (by norm_num)
  let logarithm : Bound (log 2) := (Directed.logRational 2).round.transport (by norm_num)
  let lower := maxBound (leftBound.divPos degree) logarithm
  let numerator := (exponentialBound (half.neg.mul lower)).add
    ((exponentialBound (((Bound.exact 1).sub half).mul lower)).divPos (half.sub (Bound.exact 1)))
  (numerator.divPos degree).round.transport (by simp [exponentFee])

private def tailBound :
    Bound ((1 + 2 / (25 / 2 - 1)) * exp (-(25 / 2) * log 2) /
      (25 * (1 - exp (-log 2 / 2)))) :=
  let logarithm := (Directed.logRational 2).round
  let decay := exponentialBound ((Bound.exact (-(25 / 2))).mul logarithm)
  let halfDecay := exponentialBound (logarithm.neg.divPos (Bound.exact 2))
  (((Bound.exact (1 + 2 / (25 / 2 - 1))).mul decay).divPos
    ((Bound.exact 25).mul ((Bound.exact 1).sub halfDecay))).round.transport (by norm_num)

private def remainderBound (upperBand : Bool) : Bound (pilotPoissonWindowRemainder (anchorWindow upperBand)) :=
  let left := leftBound upperBand
  let right := rightBound upperBand
  let leftHalf : Bound ((anchorWindow upperBand).left / 2) :=
    (left.divPos (Bound.exact 2)).transport (by norm_num)
  let rightHalf : Bound ((anchorWindow upperBand).right / 2) :=
    (right.divPos (Bound.exact 2)).transport (by norm_num)
  let arch := ((areaBound upperBand).mul (exponentialBound leftHalf.neg)).divPos
    ((Bound.exact 1).sub (exponentialBound ((Bound.exact (-2)).mul left)))
  let squarePowers := (((Directed.logBound (right.divPos left)).add (endpointBound 0.44 leftHalf)).add
    (endpointBound 0.48 rightHalf)).divPos (Bound.exact 2)
  let primePowers := (squarePowers.add (sumBounds (degreeBound left) 22)).add tailBound
  (arch.add primePowers).round.transport (by
    unfold pilotPoissonWindowRemainder Window.primePowerFee
    push_cast
    rw [neg_div]
    ring)

private def interceptBound (upperBand : Bool) :
    Bound (pilotPoissonWindowRemainder (anchorWindow upperBand) +
      threeDecayPoissonSlope (longWindowAreaCap (anchorWindow upperBand))
        (2 / (anchorWindow upperBand).first) (r009FrozenPoissonDecay (anchorWindow upperBand)) (5 / 4) / 5) :=
  ((remainderBound upperBand).add ((slopeBound upperBand).divPos (Bound.exact 5))).round.transport (by norm_num)

private def massExpression (upperBand : Bool) : ℝ :=
  let window := anchorWindow upperBand
  (2 * (2 / window.first) + (2 / window.first) *
    log (longWindowAreaCap window * r009FrozenPoissonDecay window / (2 / window.first) ^ 2)) / Real.pi

private def massBound (upperBand : Bool) : Bound (massExpression upperBand) :=
  let area := areaBound upperBand
  let linear := linearBound upperBand
  let decay := decayBound upperBand
  let product := (area.mul decay).divPos (linear.mul linear)
  ((((Bound.exact 2).mul linear).add (linear.mul (Directed.logBound product))).divPos piBound)
    |>.round.transport (by norm_num [massExpression, pow_two])

private def chargeBound (upperBand : Bool) :
    Bound (pilotPoissonWindowRemainder (anchorWindow upperBand) + massExpression upperBand *
      (0.2 + log (4 + r009FrozenPoissonDecay (anchorWindow upperBand) /
        (2 / (anchorWindow upperBand).first))) + (2 / (anchorWindow upperBand).first) / Real.pi) :=
  let ratio := (decayBound upperBand).divPos (linearBound upperBand)
  let logarithm := Directed.logBound ((Bound.exact 4).add ratio)
  let charge := (massBound upperBand).mul ((Bound.exact 0.2).add logarithm)
  (((remainderBound upperBand).add charge).add ((linearBound upperBand).divPos piBound))
    |>.round.transport (by norm_num)

def pilotPoissonSlopeCap (upperBand : Bool) : ℝ :=
  if upperBand then 0.1776546691198 else 0.3777653749963

def pilotPoissonInterceptCap (upperBand : Bool) : ℝ :=
  if upperBand then 0.252237923025 else 0.460043649610

def pilotPoissonMassCap (upperBand : Bool) : ℝ :=
  if upperBand then 0.1420164203581 else 0.1731634510832

def pilotPoissonChargeCap (upperBand : Bool) : ℝ :=
  if upperBand then 0.548757250569 else 0.773052569135

private theorem boundLeOfChecks {value : ℝ} (enclosure : Bound value) (limit : ℚ)
    (valid : enclosure.valid = true) (checked : enclosure.hi ≤ limit) : value ≤ (limit : ℝ) :=
  (enclosure.sound valid).2.trans (Rat.cast_le.mpr checked)

private theorem boundPosOfChecks {value : ℝ} (enclosure : Bound value)
    (valid : enclosure.valid = true) (checked : 0 < enclosure.lo) : 0 < value :=
  (Rat.cast_pos.mpr checked).trans_le (enclosure.sound valid).1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem pilotPoissonWindow_numericCaps (upperBand : Bool) :
    let window := anchorWindow upperBand
    let envelope := r009FrozenPoissonEnvelope window
    let slope := threeDecayPoissonSlope (longWindowAreaCap window) (2 / window.first)
      (r009FrozenPoissonDecay window) (5 / 4)
    MeasureTheory.Integrable envelope ∧
      MeasureTheory.Integrable (fun y => envelope y * (0.2 + log (4 + |y|))) ∧
      slope ≤ pilotPoissonSlopeCap upperBand ∧
      pilotPoissonWindowRemainder window + slope / 5 ≤ pilotPoissonInterceptCap upperBand ∧
      poissonEnvelopeCharge envelope 0 (pilotPoissonWindowRemainder window) ≤ pilotPoissonChargeCap upperBand ∧
      poissonEnvelopeMass envelope ≤ pilotPoissonMassCap upperBand := by
  let window := anchorWindow upperBand
  have areaPos : 0 < longWindowAreaCap window := by
    cases upperBand <;>
      exact boundPosOfChecks (areaBound _) (by decide +kernel) (by decide +kernel)
  have linearPos : 0 < 2 / window.first := by
    exact div_pos (by norm_num) (window.positive.trans window.lower)
  have decayPos : 0 < r009FrozenPoissonDecay window := by
    cases upperBand <;>
      exact boundPosOfChecks (decayBound _) (by decide +kernel) (by decide +kernel)
  have separated : (2 / window.first) ^ 2 ≤ longWindowAreaCap window * r009FrozenPoissonDecay window := by
    let product := (areaBound upperBand).mul (decayBound upperBand)
    let square := (linearBound upperBand).mul (linearBound upperBand)
    have order : square.hi ≤ product.lo := by cases upperBand <;> decide +kernel
    have hl : ((product.lo : ℚ) : ℝ) ≤ longWindowAreaCap window * r009FrozenPoissonDecay window :=
      (product.sound (by cases upperBand <;> decide +kernel)).1
    have hu : (2 / window.first) * (2 / window.first) ≤ (square.hi : ℝ) :=
      (square.sound (by cases upperBand <;> decide +kernel)).2
    rw [pow_two]
    exact hu.trans ((Rat.cast_le.mpr order).trans hl)
  obtain ⟨integrable, weighted, massIdentity, _, chargeInequality⟩ :=
    poissonThreeBranchEnvelope_integrals areaPos linearPos decayPos separated (pilotPoissonWindowRemainder window)
  refine ⟨integrable, weighted, ?_, ?_, chargeInequality.trans ?_, ?_⟩
  · cases upperBand
    · exact boundLeOfChecks (slopeBound false) 0.3777653749963 (by decide +kernel) (by decide +kernel)
    · exact boundLeOfChecks (slopeBound true) 0.1776546691198 (by decide +kernel) (by decide +kernel)
  · cases upperBand
    · exact boundLeOfChecks (interceptBound false) 0.460043649610 (by decide +kernel) (by decide +kernel)
    · exact boundLeOfChecks (interceptBound true) 0.252237923025 (by decide +kernel) (by decide +kernel)
  · rw [massIdentity]
    cases upperBand
    · exact boundLeOfChecks (chargeBound false) 0.773052569135 (by decide +kernel) (by decide +kernel)
    · exact boundLeOfChecks (chargeBound true) 0.548757250569 (by decide +kernel) (by decide +kernel)
  · change poissonEnvelopeMass (poissonThreeBranchEnvelope (longWindowAreaCap window)
      (2 / window.first) (r009FrozenPoissonDecay window)) ≤ pilotPoissonMassCap upperBand
    rw [massIdentity]
    cases upperBand
    · exact boundLeOfChecks (massBound false) 0.1731634510832 (by decide +kernel) (by decide +kernel)
    · exact boundLeOfChecks (massBound true) 0.1420164203581 (by decide +kernel) (by decide +kernel)

/-- Uniform fourth-moment input for the physical long column with the frozen
endpoint constants, available to all conductor groups in the pilot. -/
theorem pilotPoissonWindow_numericFactorial [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {length ell : ℝ} (upperBand : Bool) (ordered : 46.43 ≤ length)
    (cutoffPositive : 0 < N) (cutoff : length ≤ log (N : ℝ)) (conductorUpper : log f ≤ ell) :
    let actual := pilotPoissonWindow length upperBand (by linarith)
    Integrable (fun y => pilotPoissonFourthDensity y * ‖actual.primeColumn χ N y‖ ^ 4) ∧
      (∫ y : ℝ, pilotPoissonFourthDensity y * ‖actual.primeColumn χ N y‖ ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * pilotPoissonSlopeCap upperBand ^ 3 *
          pilotPoissonCubicBudget
            (pilotPoissonInterceptCap upperBand / pilotPoissonSlopeCap upperBand + log 4.72 + ell)
            (pilotPoissonChargeCap upperBand + pilotPoissonMassCap upperBand * ell)
            (pilotPoissonMassCap upperBand) := by
  refine pilotPoissonWindow_factorialFourth χ conductor primitive upperBand le_rfl ordered
    cutoffPositive cutoff ?_ ?_ ?_ ?_ conductorUpper (pilotPoissonWindow_numericCaps upperBand)
  all_goals cases upperBand <;>
    norm_num [pilotPoissonSlopeCap, pilotPoissonInterceptCap, pilotPoissonChargeCap, pilotPoissonMassCap]

/-- The exponential-budget version with the same certified frozen constants. -/
theorem pilotPoissonWindow_numericChernoff [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ}
    [NeZero f] (χ : DirichletCharacter ℂ f) (conductor : 1 < f) (primitive : χ.IsPrimitive)
    {length k : ℝ} (upperBand : Bool) (ordered : 46.43 ≤ length)
    (cutoffPositive : 0 < N) (cutoff : length ≤ log (N : ℝ))
    (kPos : 0 < k) (kSmall : 3 * k < 1) :
    let actual := pilotPoissonWindow length upperBand (by linarith)
    Integrable (fun y => r009PoissonMellinDensity 0 y * ‖actual.primeColumn χ N y‖ ^ 4) ∧
      (∫ y : ℝ, r009PoissonMellinDensity 0 y * ‖actual.primeColumn χ N y‖ ^ 4) ≤
        r009PoissonFourthPowerBound k f (pilotPoissonSlopeCap upperBand)
          (pilotPoissonInterceptCap upperBand) (pilotPoissonChargeCap upperBand)
          (pilotPoissonMassCap upperBand) := by
  refine pilotPoissonWindow_chernoffFourth χ conductor primitive upperBand le_rfl ordered
    cutoffPositive cutoff kPos kSmall ?_ ?_ (pilotPoissonWindow_numericCaps upperBand)
  all_goals cases upperBand <;> norm_num [pilotPoissonSlopeCap, pilotPoissonMassCap]

#print axioms pilotPoissonWindow_numericCaps
#print axioms pilotPoissonWindow_numericFactorial
#print axioms pilotPoissonWindow_numericChernoff

end

end UnifiedSievePilot
