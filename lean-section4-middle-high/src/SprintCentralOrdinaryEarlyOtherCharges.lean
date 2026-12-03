import SprintCentralOrdinaryEarlyRankFive

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

noncomputable section

def centralEarlySingleAnchorAt (mark : ℚ) : ℝ :=
  let cutoff := ((centralEarlyTestedSlope - mark) * 30 : ℚ)
  let primePrice := centralEarlyPrimeDensityPrice (cutoff : ℝ)
  (3 / 2) * exp (-(cutoff : ℝ)) * primePrice * (primePrice + exp (-(cutoff : ℝ))) *
    (exp (-(mark : ℝ) * 90 / 6) + centralEarlyPrimeDensityPrice ((mark : ℝ) * 45))

def centralEarlySingleAnchor : ℝ :=
  224.585 * (centralEarlySingleAnchorAt (21 / 80) + centralEarlySingleAnchorAt (3 / 32)) / 2

def centralEarlySingleAnchorAtBound (mark : ℚ) : Bound (centralEarlySingleAnchorAt mark) :=
  let cutoff := (Bound.exact ((centralEarlyTestedSlope - mark) * 30)).round
  let price := centralEarlyPrimeDensityPriceBound cutoff
  let exponential := centralLateAPExp ((Bound.exact 0).sub cutoff).round
  let top := ((((Bound.exact (3 / 2)).mul exponential).mul price).mul (price.add exponential)).round
  let below := (centralLateAPExp (Bound.exact (-mark * 90 / 6)).round).add
    (centralEarlyPrimeDensityPriceBound (Bound.exact (mark * 45)).round)
  (top.mul below).round.transport (by
    unfold centralEarlySingleAnchorAt
    push_cast
    simp only [sub_eq_add_neg, zero_add])

private def centralEarlySingleAnchorBound : Bound centralEarlySingleAnchor :=
  (((Bound.exact 224.585).mul ((centralEarlySingleAnchorAtBound (21 / 80)).add
    (centralEarlySingleAnchorAtBound (3 / 32)))).divPos (Bound.exact 2)).round.transport
    (by unfold centralEarlySingleAnchor; norm_num)

theorem centralEarlySingleAnchor_le : centralEarlySingleAnchor ≤ 0.001171 := by
  have enclosed := (centralEarlySingleAnchorBound.sound (by decide +kernel)).2
  have checked : centralEarlySingleAnchorBound.hi ≤ (0.001171 : ℚ) := by decide +kernel
  exact enclosed.trans (by simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr checked)

def centralEarlyTailSupport : ℚ := 19 / 40 - 3 * (3 / 32)

def centralEarlyTailDensity : ℚ :=
  1.02 / (centralEarlyTailSupport * 90) * (1 + 1 / (centralEarlyTailSupport * 90 - 4)) +
    1 / (2 * centralEarlyFrozenCutoff)

def centralEarlyTailCharge (length : ℝ) : ℝ :=
  224.585 * 0.0001455 *
    (exp ((-centralEarlyTailSupport * 45 : ℚ) : ℝ) +
      (centralEarlyTailDensity : ℝ) *
        (cosh (centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix 251 : ℝ)) - 1))

def centralEarlyTailChargeBound {length : ℝ} (height : Bound length) :
    Bound (centralEarlyTailCharge length) :=
  let residual := ((centralEarlyHarmonicEnvelopeBound height).sub
    (Bound.exact (tailLastPrimeReciprocalPrefix 251)).round).round
  let coshMinusOne := (centralLateAPCoshRemainder residual).add
    ((centralLateAPPow residual 2).divPos (Bound.exact 2))
  let constant := centralLateAPExp (Bound.exact (-centralEarlyTailSupport * 45)).round
  let main := (Bound.exact centralEarlyTailDensity).round.mul coshMinusOne
  ((Bound.exact (224.585 * 0.0001455)).mul (constant.add main)).round.transport (by
    unfold centralEarlyTailCharge sprintTailCoshRemainder
    push_cast
    ring)

private theorem centralEarlyTailCharge_checked {length : ℝ} {height : Bound length} {limit : ℚ}
    (valid : (centralEarlyTailChargeBound height).valid = true)
    (below : (centralEarlyTailChargeBound height).hi ≤ limit) :
    centralEarlyTailCharge length ≤ (limit : ℝ) :=
  ((centralEarlyTailChargeBound height).sound valid).2.trans ((Rat.cast_le (K := ℝ)).mpr below)

theorem centralEarlyTailCharge_at90 : centralEarlyTailCharge 90 ≤ 0.000355 := by
  simpa only [Rat.cast_ofScientific] using (centralEarlyTailCharge_checked (limit := 0.000355)
    (height := (Bound.exact 90).transport (by norm_num)) (by decide +kernel) (by decide +kernel))

theorem centralEarlyTailCharge_at108 : centralEarlyTailCharge 108 ≤ 0.000763 := by
  simpa only [Rat.cast_ofScientific] using (centralEarlyTailCharge_checked (limit := 0.000763)
    (height := (Bound.exact 108).transport (by norm_num)) (by decide +kernel) (by decide +kernel))

theorem centralEarlySingleDecay_at108 :
    (0.001171 : ℝ) * (90 / 108)^3 * exp (-(((centralEarlyTestedSlope - 21 / 80 : ℚ) : ℝ) / 3) * (108 - 90)) ≤
      0.000188 := by
  let decay := centralLateAPExp (Bound.exact (-(centralEarlyTestedSlope - 21 / 80) * 6)).round
  let enclosing := (Bound.exact (0.001171 * (90 / 108)^3)).mul decay
  have actual := (enclosing.sound (by decide +kernel)).2
  have upper : enclosing.hi ≤ (0.000188 : ℚ) := by decide +kernel
  have upperReal := (Rat.cast_le (K := ℝ)).mpr upper
  dsimp [enclosing, decay] at actual
  push_cast at actual
  have goalEq : -((centralEarlyTestedSlope : ℝ) - (21 / 80 : ℝ)) * 6 =
      -(((centralEarlyTestedSlope : ℝ) - (21 / 80 : ℝ)) / 3) * (108 - 90) := by ring
  rw [goalEq] at actual
  simpa only [Rat.cast_ofScientific, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using actual.trans upperReal

theorem centralEarlyResidualDecay_at108 : (0.000746 : ℝ) * exp (-0.14 * (108 - 90)) ≤ 0.000061 := by
  let enclosing := (Bound.exact 0.000746).mul
    (centralLateAPExp (Bound.exact (-0.14 * 18))).round
  have actual := (enclosing.sound (by decide +kernel)).2
  have upper : enclosing.hi ≤ (0.000061 : ℚ) := by decide +kernel
  have upperReal := (Rat.cast_le (K := ℝ)).mpr upper
  dsimp [enclosing] at actual
  push_cast at actual
  convert actual.trans upperReal using 1 <;> norm_num

end
end UnifiedSievePilot
