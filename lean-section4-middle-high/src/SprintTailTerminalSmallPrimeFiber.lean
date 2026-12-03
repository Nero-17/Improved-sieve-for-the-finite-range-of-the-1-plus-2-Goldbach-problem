import SprintTailTerminalSmallPrimeAnchor

namespace UnifiedSievePilot

open Real Finset

noncomputable section

/-- The finite last-prime fiber retains the actual sampled charge. -/
def sprintTailTerminalSmallPrimeCutoff (length effective charge : ℝ) : ℝ :=
  exp (effective * length - charge)

theorem sprintTailTerminal_smallPrimeCutoff_log {length effective charge : ℝ} :
    log (sprintTailTerminalSmallPrimeCutoff length effective charge) = effective * length - charge := by
  exact log_exp _

set_option maxHeartbeats 1200000 in
/-- Exact finite-fiber counting transport. The high ranks use the hyperbolic
remainder, and the two triple terms retain their separate physical cutoffs. -/
theorem sprintTailTerminal_smallPrime_fiber_le
    {length effective charge angular unmarkedHigh markedHigh unmarkedTriple markedTriple : ℝ}
    (tail : 280 ≤ length) (effectiveLower : 0.4756659 ≤ effective) (chargeUpper : charge ≤ 17)
    (angularNN : 0 ≤ angular)
    (angularUpper : angular ≤ sprintTailCoshRemainder (2.264 + log (length / 280)))
    (unmarkedHighUpper :
      let cutoff := sprintTailTerminalSmallPrimeCutoff length effective charge
      unmarkedHigh ≤ cutoff ^ (9 / 10 : ℝ) + 1 +
        1.25506 * cutoff * angular / ((9 / 10) * log cutoff))
    (markedHighUpper :
      let cutoff := sprintTailTerminalSmallPrimeCutoff length effective charge
      markedHigh ≤ (1.058 * cutoff / ((3 / 32) * length)) * angular)
    (unmarkedTripleUpper : unmarkedTriple ≤ exp (3 * (3 / 32) * length))
    (markedTripleUpper : markedTriple ≤
      1.058 * exp (effective * length - ((effective - 21 / 80) / 3) * length) *
        (1 / ((21 / 80) * length) + 2 / ((3 / 32) * length))) :
    unmarkedHigh + unmarkedTriple + (markedHigh + markedTriple) / 2 ≤
      sprintTailTerminalSmallPrimeCutoff length effective charge *
        sprintTailTerminalSmallPrimeShape effective length := by
  let cutoff := sprintTailTerminalSmallPrimeCutoff length effective charge
  let remainder := sprintTailCoshRemainder (2.264 + log (length / 280))
  have cutoffPositive : 0 < cutoff := exp_pos _
  have lengthPositive : 0 < length := by linarith only [tail]
  have effectivePositive : 0 < effective := by linarith only [effectiveLower]
  have levelPositive : 0 < effective * length - 17 := by
    have effectiveRoom := mul_le_mul_of_nonneg_left tail effectivePositive.le
    linarith only [effectiveRoom, effectiveLower]
  have logLower : effective * length - 17 ≤ log cutoff := by
    rw [sprintTailTerminal_smallPrimeCutoff_log]
    linarith only [chargeUpper]
  have logPositive : 0 < log cutoff := levelPositive.trans_le logLower
  have first : cutoff ^ (9 / 10 : ℝ) ≤ cutoff * exp (-0.1 * (effective * length - 17)) := by
    calc
      _ = exp (log cutoff + -0.1 * log cutoff) := by rw [rpow_def_of_pos cutoffPositive]; congr 1; ring
      _ = cutoff * exp (-0.1 * log cutoff) := by rw [exp_add, exp_log cutoffPositive]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [logLower])) cutoffPositive.le
  have second : 1 ≤ cutoff * exp (-(effective * length - 17)) := by
    calc
      _ = exp (log cutoff + -log cutoff) := by simp
      _ ≤ exp (log cutoff + -(effective * length - 17)) := exp_le_exp.mpr (by linarith only [logLower])
      _ = _ := by rw [exp_add, exp_log cutoffPositive]
  have coefficient : 1.25506 / ((9 / 10) * log cutoff) ≤ 1.25506 / (0.9 * (effective * length - 17)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [logLower]
  have mainUnmarked : 1.25506 * cutoff * angular / ((9 / 10) * log cutoff) ≤
      cutoff * (1.25506 / (0.9 * (effective * length - 17)) * remainder) := by
    calc
      _ = cutoff * (1.25506 / ((9 / 10) * log cutoff) * angular) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul coefficient angularUpper angularNN (by positivity))
        cutoffPositive.le
  have mainMarked : markedHigh / 2 ≤ cutoff * (1.058 / (2 * (3 / 32) * length) * remainder) := by
    calc
      _ ≤ ((1.058 * cutoff / ((3 / 32) * length)) * angular) / 2 :=
        div_le_div_of_nonneg_right markedHighUpper (by norm_num)
      _ = cutoff * (1.058 / (2 * (3 / 32) * length) * angular) := by
        field_simp [lengthPositive.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left angularUpper (by positivity))
        cutoffPositive.le
  have unmarkedThree : unmarkedTriple ≤ cutoff * exp ((3 * (3 / 32) - effective) * length + 17) := by
    apply unmarkedTripleUpper.trans
    unfold cutoff sprintTailTerminalSmallPrimeCutoff
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [chargeUpper]
  have markedExp : exp (effective * length - ((effective - 21 / 80) / 3) * length) ≤
      cutoff * exp (17 - ((effective - 21 / 80) / 3) * length) := by
    unfold cutoff sprintTailTerminalSmallPrimeCutoff
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith only [chargeUpper]
  have markedThree : markedTriple / 2 ≤
      cutoff * ((1 / 2) * 1.058 * exp (17 - ((effective - 21 / 80) / 3) * length) *
        (1 / ((21 / 80) * length) + 2 / ((3 / 32) * length))) := by
    have maximum := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left markedExp (show (0 : ℝ) ≤ 1.058 by norm_num))
      (show 0 ≤ 1 / ((21 / 80) * length) + 2 / ((3 / 32) * length) by positivity)
    have divided := div_le_div_of_nonneg_right (markedTripleUpper.trans maximum) (show (0 : ℝ) ≤ 2 by norm_num)
    convert divided using 1 <;> ring
  have ordinary : unmarkedHigh ≤ cutoff * exp (-0.1 * (effective * length - 17)) +
      cutoff * exp (-(effective * length - 17)) +
      cutoff * (1.25506 / (0.9 * (effective * length - 17)) * remainder) :=
    unmarkedHighUpper.trans (add_le_add (add_le_add first second) mainUnmarked)
  calc
    _ ≤ cutoff * exp (-0.1 * (effective * length - 17)) +
      cutoff * exp (-(effective * length - 17)) +
      cutoff * (1.25506 / (0.9 * (effective * length - 17)) * remainder) +
      cutoff * (1.058 / (2 * (3 / 32) * length) * remainder) +
      cutoff * exp ((3 * (3 / 32) - effective) * length + 17) +
      cutoff * ((1 / 2) * 1.058 * exp (17 - ((effective - 21 / 80) / 3) * length) *
        (1 / ((21 / 80) * length) + 2 / ((3 / 32) * length))) := by
      linarith only [ordinary, mainMarked, unmarkedThree, markedThree]
    _ = _ := by unfold cutoff remainder sprintTailTerminalSmallPrimeShape; ring

/-- Pointwise sum before averaging the last tested coordinates. -/
theorem sprintTailTerminal_smallPrime_fiber_sum
    (lastPrimes : Finset ℕ) {length effective : ℝ}
    (count mass fullMass sampledCharge : ℕ → ℝ)
    (countNonnegative : ∀ p ∈ lastPrimes, 0 ≤ count p)
    (massNonnegative : ∀ p ∈ lastPrimes, 0 ≤ fullMass p)
    (massBound : ∀ p ∈ lastPrimes, mass p ≤ fullMass p)
    (countBound : ∀ p ∈ lastPrimes, count p ≤
      sprintTailTerminalSmallPrimeCutoff length effective (sampledCharge p) *
        sprintTailTerminalSmallPrimeShape effective length) :
    (∑ p ∈ lastPrimes, count p * mass p) ≤
      exp (effective * length) *
        ((∑ p ∈ lastPrimes, fullMass p * exp (-sampledCharge p)) *
          sprintTailTerminalSmallPrimeShape effective length) := by
  let shape := sprintTailTerminalSmallPrimeShape effective length
  have each (p : ℕ) (hp : p ∈ lastPrimes) :
      count p * mass p ≤ (exp (effective * length) * shape) *
        (fullMass p * exp (-sampledCharge p)) := by
    calc
      _ ≤ count p * fullMass p :=
        mul_le_mul_of_nonneg_left (massBound p hp) (countNonnegative p hp)
      _ ≤ (sprintTailTerminalSmallPrimeCutoff length effective (sampledCharge p) * shape) * fullMass p :=
        mul_le_mul_of_nonneg_right (countBound p hp) (massNonnegative p hp)
      _ = _ := by unfold sprintTailTerminalSmallPrimeCutoff; rw [sub_eq_add_neg, exp_add]; ring
  calc
    _ ≤ ∑ p ∈ lastPrimes, (exp (effective * length) * shape) *
        (fullMass p * exp (-sampledCharge p)) := sum_le_sum each
    _ = _ := by rw [← mul_sum]; ring

#print axioms sprintTailTerminal_smallPrime_fiber_le
#print axioms sprintTailTerminal_smallPrime_fiber_sum

end

end UnifiedSievePilot
