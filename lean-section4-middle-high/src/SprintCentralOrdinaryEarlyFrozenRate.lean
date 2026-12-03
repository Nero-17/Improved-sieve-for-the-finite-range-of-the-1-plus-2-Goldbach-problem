import SprintCentralOrdinaryEarlyPairData
import SprintCentralOrdinaryLastPrimeMass

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

noncomputable section

def centralEarlyTestedSlope : ℚ := (19 / 40) / 0.9963

def centralEarlyFrozenCutoff : ℚ := (3 / 32) * 90

def centralEarlyFrozenSplit : ℚ := (centralEarlyTestedSlope - 21 / 80) * 30

def centralEarlyFrozenThreshold (r : ℕ) : ℚ :=
  max (centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r -
    2 * centralEarlyFrozenCutoff - 4) centralEarlyFrozenCutoff

def centralEarlyFrozenBoxRate (r : ℕ) : ℝ :=
  exp (centralLastPrimeMaxCharge r : ℝ) * exp (-3 * (centralEarlyFrozenSplit : ℝ)) *
    min (1 / (centralEarlyFrozenThreshold r : ℝ)) (centralEarlyPrimeDensityPrice (21 / 80 * 90))

def centralEarlyFrozenCubeRate (r right : ℕ) : ℝ :=
  exp (centralLastPrimeMaxCharge r : ℝ) *
    min (1 / (centralEarlyFrozenThreshold r : ℝ))
      (centralEarlyPrimeDensityPrice (max (centralEarlyFrozenThreshold r : ℝ)
        ((centralEarlyTestedSlope * 90 : ℚ) - 3 * log (right : ℝ))))

def centralEarlyFrozenHarmonicRate (r firstRight secondRight : ℕ) : ℝ :=
  min (1 / (centralEarlyFrozenThreshold r : ℝ))
    (centralEarlyPrimeDensityPrice (max (centralEarlyFrozenThreshold r : ℝ)
      ((centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r : ℚ) -
        log (firstRight : ℝ) - log (secondRight : ℝ))))

def centralEarlyFrozenBoxRateBound (r : ℕ) : Bound (centralEarlyFrozenBoxRate r) :=
  let threshold := (Bound.exact (centralEarlyFrozenThreshold r)).round
  let chargeExp := centralLateAPExp (Bound.exact (centralLastPrimeMaxCharge r)).round
  let splitExp := centralLateAPExp (Bound.exact (-3 * centralEarlyFrozenSplit)).round
  let box := centralEarlyPairMinimum ((Bound.exact 1).divPos threshold)
    (centralEarlyPrimeDensityPriceBound (Bound.exact (21 / 80 * 90)))
  ((chargeExp.mul splitExp).mul box).round.transport (by
    unfold centralEarlyFrozenBoxRate
    push_cast
    norm_num)

def centralEarlyFrozenCubeRateBound (r right : ℕ) : Bound (centralEarlyFrozenCubeRate r right) :=
  let threshold := (Bound.exact (centralEarlyFrozenThreshold r)).round
  let chargeExp := centralLateAPExp (Bound.exact (centralLastPrimeMaxCharge r)).round
  let logRight := centralEarlyNaturalLog right
  let size := centralEarlyPairMaximum threshold
    (((Bound.exact (centralEarlyTestedSlope * 90)).sub ((Bound.exact 3).mul logRight)).round)
  let cube := centralEarlyPairMinimum ((Bound.exact 1).divPos threshold) (centralEarlyPrimeDensityPriceBound size)
  (chargeExp.mul cube).round.transport (by
    unfold centralEarlyFrozenCubeRate
    norm_num)

def centralEarlyFrozenHarmonicRateBound (r firstRight secondRight : ℕ) :
    Bound (centralEarlyFrozenHarmonicRate r firstRight secondRight) :=
  let threshold := (Bound.exact (centralEarlyFrozenThreshold r)).round
  let first := centralEarlyNaturalLog firstRight
  let second := centralEarlyNaturalLog secondRight
  let size := centralEarlyPairMaximum threshold
    ((((Bound.exact (centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r)).sub
      first).sub second).round)
  (centralEarlyPairMinimum ((Bound.exact 1).divPos threshold) (centralEarlyPrimeDensityPriceBound size)).round.transport
    (by unfold centralEarlyFrozenHarmonicRate; norm_num)

end
end UnifiedSievePilot
