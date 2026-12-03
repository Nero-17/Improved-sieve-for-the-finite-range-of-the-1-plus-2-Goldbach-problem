import SprintTailSelbergMass
import SprintTailSwitchedRadius
import ChenSections.MiddleRevisedCentralSelbergG7Estimate

namespace UnifiedSievePilot

open Real ChenSections ChenSections.MiddleRevised

/-- The exact actual all-divisor denominator pays the historical G₇ lower
bound evaluated at the continuous moving level. -/
theorem sprintTailSwitched_actualGSeven_lower {length : ℝ} (tail : 280 ≤ length) :
    let radius := switchedRadius length
    (5 / (32 * UpperProduct.infiniteTwinProduct)) * (log radius + 2.535) ≤
      switchedDivisorMass (switchedEligiblePrimes ⌊radius⌋₊) ⌊radius⌋₊ := by
  intro radius
  let effectiveLength := (80 / 19 : ℝ) * (log radius + 4)
  have oldLengthLower : 90 ≤ effectiveLength := by
    unfold effectiveLength
    linarith only [sprintSwitched_actualRadiusLog_tail tail]
  have logRadius : (19 / 80 : ℝ) * effectiveLength - 4 = log radius := by
    unfold effectiveLength
    ring
  have oldRadius : upperSwitchSelbergLevel effectiveLength = radius := by
    unfold upperSwitchSelbergLevel
    rw [logRadius, exp_log (switchedRadius_pos length)]
  have oldShift : (19 / 80 : ℝ) * effectiveLength - 1.465 = log radius + 2.535 := by
    linarith only [logRadius]
  have estimate := upperSwitchSelbergG7Estimate oldLengthLower
  unfold UpperSwitchSelbergG7Estimate at estimate
  rw [oldRadius, oldShift] at estimate
  exact estimate.trans (sprintTailGSeven_le_divisorMass radius)

#print axioms sprintTailSwitched_actualGSeven_lower

end UnifiedSievePilot
