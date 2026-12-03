import ChenSections.MiddleRevisedCentralFrequencyActualGroup
import ChenSections.MiddleRevisedCentralFrequencyHighMellinCaps
import ChenSections.MiddleRevisedCentralFrequencyLowPrice

namespace ChenSections.MiddleRevised

open Real

noncomputable section

/-- The length contribution in the high conductor sum, including both head averages. -/
def commonFrequencyHighLengthTerm (length anchor shortMass : ℝ) : ℝ :=
  let level := upperSwitchSelbergLevel length
  (17 / 225) * commonFrequencyConductorLength level (commonFrequencyHarmonicUpper level)
    (commonFrequencyHighShortTop length) (commonFrequencyShortBeta anchor shortMass)
    (commonFrequencyConductorLogWidth length) (commonFrequencyMinimumConductor length)

/-- The actual large-sieve conductor factor after cancellation of the large-prime correction. -/
def commonFrequencyHighConductorFactor (length anchor shortMass : ℝ) : ℝ :=
  let level := upperSwitchSelbergLevel length
  let harmonic := commonFrequencyHarmonicUpper level
  level ^ 2 * exp (commonFrequencyConductorTau * length) *
    sqrt (2 * commonFrequencyHighK length * commonFrequencyConductorA level harmonic *
      (commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length anchor shortMass))

def commonFrequencyHighMellinPrice (shortMass longMass offset slope length : ℝ) : ℝ :=
  (0.25457 / 4) * sqrt (shortMass * longMass) * (offset + slope * commonFrequencyHighLogMoment length)

def commonFrequencyHighPriceAt (anchor length mellinCap longCap shortCap lengthCap : ℝ) : ℝ :=
  (362 * (3 / 32)) * (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor)) *
    (length / ((19 / 80) * length - 1.465)) ^ 2 *
    sqrt (2 * 1.252 * longCap * (shortCap + lengthCap)) * mellinCap *
    exp (((2 + 1 / 200) * (19 / 80) + 0.002189 - 1 / 2) * length - 4 * (2 + 1 / 200))

/-- The price at a frozen row with rational directed caps for its three conductor terms. -/
def commonFrequencyHighFrozenPrice (anchor mellinCap longCap shortCap lengthCap : ℝ) : ℝ :=
  commonFrequencyHighPriceAt anchor anchor mellinCap longCap shortCap lengthCap

/-- The normalized physical high contribution, retaining the actual conductor length term. -/
def commonFrequencyHighNormalizedPrice (anchor shortMass longMass offset slope length : ℝ) : ℝ :=
  let level := upperSwitchSelbergLevel length
  let harmonic := commonFrequencyHarmonicUpper level
  commonFrequencyHighPriceAt anchor length (commonFrequencyHighMellinPrice shortMass longMass offset slope length)
    (commonFrequencyConductorA level harmonic) (commonFrequencyConductorB level harmonic)
    (commonFrequencyHighLengthTerm length anchor shortMass)

theorem commonFrequency_highMellinPrice_nonneg {length shortMass longMass offset slope : ℝ} (lengthLower : 90 ≤ length)
    (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope) :
    0 ≤ commonFrequencyHighMellinPrice shortMass longMass offset slope length := by
  have logMoment : 0 ≤ commonFrequencyHighLogMoment length := by
    unfold commonFrequencyHighLogMoment upperSwitchSelbergLevel
    rw [log_mul (by norm_num) (pow_ne_zero 2 (exp_pos _).ne'), log_pow, log_exp]
    apply add_nonneg
    · exact add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (by norm_num) (by linarith))
    · exact log_nonneg (by norm_num)
  unfold commonFrequencyHighMellinPrice
  positivity

theorem commonFrequency_highPrice_from_normalizer {anchor shortMass longMass offset slope length : ℝ}
    (anchorLower : 90 ≤ anchor) (lengthLower : 90 ≤ length)
    (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope) :
    (362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchEulerCorrection anchor /
        ((1 - upperSwitchEulerError anchor) * (log (upperSwitchSelbergLevel length) + 2.535) ^ 2)) *
      (commonFrequencyHighConductorFactor length anchor shortMass *
        commonFrequencyHighMellinPrice shortMass longMass offset slope length) ≤
      commonFrequencyHighNormalizedPrice anchor shortMass longMass offset slope length := by
  have levelPositive : 0 < upperSwitchSelbergLevel length := exp_pos _
  have eulerPos : 0 ≤ upperSwitchEulerCorrection anchor := (upperSwitchEulerCorrection_bounds anchorLower).1
  have errorPos : 0 ≤ 1 - upperSwitchEulerError anchor := by
    linarith [upperSwitchEulerError_le anchorLower]
  have rootExponent :
      sqrt (upperSwitchSelbergLevel length ^ (1 / 100 : ℝ)) = exp (((19 / 80) * length - 4) / 200) := by
    rw [upperSwitchSelbergLevel, rpow_def_of_pos (exp_pos _), log_exp, sqrt_eq_rpow,
      rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  have splitRoot (x y z : ℝ) :
      sqrt (2 * commonFrequencyHighK length * x * (y + z)) =
        exp (((19 / 80) * length - 4) / 200) * sqrt (2 * 1.252 * x * (y + z)) := by
    unfold commonFrequencyHighK
    rw [show 2 * (1.252 * upperSwitchSelbergLevel length ^ (1 / 100 : ℝ)) * x * (y + z) =
      upperSwitchSelbergLevel length ^ (1 / 100 : ℝ) * (2 * 1.252 * x * (y + z)) by ring,
      sqrt_mul (rpow_nonneg levelPositive.le _), rootExponent]
  have exponentOrder :
      exp (((2 + 1 / 200) * (19 / 80) + commonFrequencyConductorTau - 1 / 2) * length -
        4 * (2 + 1 / 200)) ≤
        exp (((2 + 1 / 200) * (19 / 80) + 0.002189 - 1 / 2) * length - 4 * (2 + 1 / 200)) := by
    have scaled := mul_le_mul_of_nonneg_right commonFrequency_tau_le_lowPriceRate (show 0 ≤ length by linarith)
    apply exp_le_exp.mpr
    linarith only [scaled]
  let level := upperSwitchSelbergLevel length
  let harmonic := commonFrequencyHarmonicUpper level
  let root := sqrt (2 * 1.252 * commonFrequencyConductorA level harmonic *
    (commonFrequencyConductorB level harmonic + commonFrequencyHighLengthTerm length anchor shortMass))
  let price := commonFrequencyHighMellinPrice shortMass longMass offset slope length
  let scale := (362 * (3 / 32)) * (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor)) *
    (length / ((19 / 80) * length - 1.465)) ^ 2 * root * price
  have priceNonneg : 0 ≤ price := commonFrequency_highMellinPrice_nonneg lengthLower offsetNonneg slopeNonneg
  have rootNonneg : 0 ≤ root := sqrt_nonneg _
  have scaleNonneg : 0 ≤ scale := by unfold scale; positivity
  calc
    _ = scale * exp (((2 + 1 / 200) * (19 / 80) + commonFrequencyConductorTau - 1 / 2) * length -
        4 * (2 + 1 / 200)) := by
      unfold commonFrequencyHighConductorFactor
      dsimp only
      rw [splitRoot]
      change 362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchEulerCorrection anchor /
          ((1 - upperSwitchEulerError anchor) * (log level + 2.535) ^ 2) *
        (level ^ 2 * exp (commonFrequencyConductorTau * length) *
          (exp (((19 / 80) * length - 4) / 200) * root) * price) = _
      have levelLog : log level = (19 / 80) * length - 4 := by unfold level upperSwitchSelbergLevel; exact log_exp _
      have levelSquare : level ^ 2 = exp (2 * ((19 / 80) * length - 4)) := by
        unfold level upperSwitchSelbergLevel
        rw [pow_two, ← exp_add]
        congr 1
        ring
      rw [levelLog, levelSquare]
      have exponential : exp (-length / 2) * exp (2 * ((19 / 80) * length - 4)) *
          exp (commonFrequencyConductorTau * length) * exp (((19 / 80) * length - 4) / 200) =
        exp (((2 + 1 / 200) * (19 / 80) + commonFrequencyConductorTau - 1 / 2) * length -
          4 * (2 + 1 / 200)) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        ring
      rw [← exponential]
      unfold scale
      simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exponentOrder scaleNonneg

#print axioms commonFrequency_highPrice_from_normalizer

end

end ChenSections.MiddleRevised
