import SprintTailTerminalLargePrimeAnchor
import SprintTailTerminalLargePrime

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The reduced product cutoff on the fibers with large last tested prime. -/
def sprintTailTerminalLargePrimeCutoff (length effective last : ℝ) : ℝ :=
  exp (effective * length) / last^3

theorem sprintTailTerminal_largePrimeCutoff_log {length effective last : ℝ}
    (effectiveLower : 0.475 ≤ effective) (lengthNN : 0 ≤ length)
    (lastPositive : 0 < last) (lastUpper : last ≤ exp ((3 / 32) * length)) :
    0.19375 * length ≤ log (sprintTailTerminalLargePrimeCutoff length effective last) := by
  have logLast := log_le_log lastPositive lastUpper
  rw [log_exp] at logLast
  have level := mul_le_mul_of_nonneg_right effectiveLower lengthNN
  unfold sprintTailTerminalLargePrimeCutoff
  rw [log_div (exp_pos _).ne' (pow_ne_zero 3 lastPositive.ne'), log_exp, log_pow]
  linarith only [logLast, level]

set_option maxHeartbeats 900000 in
/-- Combine the unmarked odd-rank estimate and the marked even-rank estimate
on a single large last-prime fiber, with the one-half mark weight. -/
theorem sprintTailTerminal_largePrime_fiber_le {length effective last angular unmarked marked : ℝ}
    (tail : 280 ≤ length) (effectiveLower : 0.475 ≤ effective)
    (lastPositive : 0 < last) (lastUpper : last ≤ exp ((3 / 32) * length))
    (angularNN : 0 ≤ angular)
    (angularUpper : angular ≤ cosh (1.547 + log (length / 280)) - 1)
    (unmarkedUpper :
      let cutoff := sprintTailTerminalLargePrimeCutoff length effective last
      unmarked ≤ cutoff ^ (9 / 10 : ℝ) + 1 +
        1.25506 * cutoff * angular / ((9 / 10) * log cutoff))
    (markedUpper :
      let cutoff := sprintTailTerminalLargePrimeCutoff length effective last
      marked ≤ (1.058 * cutoff / ((3 / 32) * length)) * angular) :
    unmarked + marked / 2 ≤
      sprintTailTerminalLargePrimeCutoff length effective last * sprintTailTerminalLargePrimeShape length := by
  let cutoff := sprintTailTerminalLargePrimeCutoff length effective last
  let remainder := cosh (1.547 + log (length / 280)) - 1
  have cutoffPositive : 0 < cutoff := by
    unfold cutoff sprintTailTerminalLargePrimeCutoff
    positivity
  have lengthPositive : 0 < length := by linarith only [tail]
  have logLower : 0.19375 * length ≤ log cutoff :=
    sprintTailTerminal_largePrimeCutoff_log effectiveLower lengthPositive.le lastPositive lastUpper
  have logPositive : 0 < log cutoff := lt_of_lt_of_le (by positivity) logLower
  have remainderNN : 0 ≤ remainder := angularNN.trans angularUpper
  have first : cutoff ^ (9 / 10 : ℝ) ≤ cutoff * exp (-0.1 * 0.19375 * length) := by
    calc
      _ = exp (log cutoff + -0.1 * log cutoff) := by
        rw [rpow_def_of_pos cutoffPositive]
        congr 1
        ring
      _ = cutoff * exp (-0.1 * log cutoff) := by rw [exp_add, exp_log cutoffPositive]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [logLower])) cutoffPositive.le
  have second : 1 ≤ cutoff * exp (-0.19375 * length) := by
    calc
      _ = exp (log cutoff + -log cutoff) := by simp
      _ ≤ exp (log cutoff + -0.19375 * length) := exp_le_exp.mpr (by linarith only [logLower])
      _ = _ := by rw [exp_add, exp_log cutoffPositive]
  have coefficient : 1.25506 / ((9 / 10) * log cutoff) ≤ 1.25506 / (0.9 * 0.19375 * length) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [logLower]
  have mainUnmarked : 1.25506 * cutoff * angular / ((9 / 10) * log cutoff) ≤
      cutoff * (1.25506 / (0.9 * 0.19375 * length) * remainder) := by
    calc
      _ = cutoff * (1.25506 / ((9 / 10) * log cutoff) * angular) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul coefficient angularUpper angularNN (by positivity))
        cutoffPositive.le
  have mainMarked : marked / 2 ≤ cutoff * (1.058 / (2 * (3 / 32) * length) * remainder) := by
    calc
      _ ≤ ((1.058 * cutoff / ((3 / 32) * length)) * angular) / 2 :=
        div_le_div_of_nonneg_right markedUpper (by norm_num)
      _ = cutoff * (1.058 / (2 * (3 / 32) * length) * angular) := by
        field_simp [lengthPositive.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left angularUpper (by positivity))
        cutoffPositive.le
  calc
    _ ≤ cutoff ^ (9 / 10 : ℝ) + 1 + 1.25506 * cutoff * angular / ((9 / 10) * log cutoff) +
      cutoff * (1.058 / (2 * (3 / 32) * length) * remainder) := add_le_add unmarkedUpper mainMarked
    _ ≤ cutoff * exp (-0.1 * 0.19375 * length) + cutoff * exp (-0.19375 * length) +
      cutoff * (1.25506 / (0.9 * 0.19375 * length) * remainder) +
      cutoff * (1.058 / (2 * (3 / 32) * length) * remainder) := by
      linarith only [first, second, mainUnmarked]
    _ = _ := by unfold cutoff remainder sprintTailTerminalLargePrimeShape; ring

set_option linter.concreteInstances false in
/-- Sum the local count bounds with actual optional-child masses. -/
theorem sprintTailTerminal_largePrime_fiber_sum [GeneralizedRiemannHypothesis]
    (lastPrimes : Finset ℕ) {length effective : ℝ} (tail : 280 ≤ length)
    (lastPrimeFacts : ∀ p ∈ lastPrimes, p.Prime ∧ 251 < p)
    (count mass : ℕ → ℝ)
    (countNonnegative : ∀ p ∈ lastPrimes, 0 ≤ count p)
    (massBound : ∀ p ∈ lastPrimes, mass p ≤ (Nat.primeCounting p : ℝ) + 1)
    (countBound : ∀ p ∈ lastPrimes, count p ≤
      sprintTailTerminalLargePrimeCutoff length effective p * sprintTailTerminalLargePrimeShape length) :
    (∑ p ∈ lastPrimes, count p * mass p) ≤
      exp (effective * length) * (0.000162 * sprintTailTerminalLargePrimeShape length) := by
  let shape := sprintTailTerminalLargePrimeShape length
  have lengthPositive : 0 < length := by linarith only [tail]
  have shapeNN : 0 ≤ shape := by
    have coshLower (x : ℝ) : 0 ≤ cosh x - 1 := by
      rw [cosh_eq, exp_neg, ← one_div]
      have identity : (exp x + 1 / exp x) / 2 - 1 = (exp x - 1)^2 / (2 * exp x) := by
        field_simp [exp_ne_zero]
        ring
      rw [identity]
      positivity
    unfold shape sprintTailTerminalLargePrimeShape
    exact add_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)
      (mul_nonneg (by positivity) (coshLower _))
  have each (p : ℕ) (hp : p ∈ lastPrimes) :
      count p * mass p ≤ (exp (effective * length) * shape) *
        (((Nat.primeCounting p : ℝ) + 1) / (p : ℝ)^3) := by
    calc
      _ ≤ count p * ((Nat.primeCounting p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (massBound p hp) (countNonnegative p hp)
      _ ≤ (sprintTailTerminalLargePrimeCutoff length effective p * shape) *
          ((Nat.primeCounting p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (countBound p hp) (by positivity)
      _ = _ := by unfold sprintTailTerminalLargePrimeCutoff; ring
  calc
    _ ≤ ∑ p ∈ lastPrimes, (exp (effective * length) * shape) *
        (((Nat.primeCounting p : ℝ) + 1) / (p : ℝ)^3) := sum_le_sum each
    _ = (exp (effective * length) * shape) *
        (∑ p ∈ lastPrimes, (((Nat.primeCounting p : ℝ) + 1) / (p : ℝ)^3)) := by rw [mul_sum]
    _ ≤ (exp (effective * length) * shape) * 0.000162 :=
      mul_le_mul_of_nonneg_left (sprintTailTerminal_largePrime_harmonic_le lastPrimes lastPrimeFacts)
        (mul_nonneg (exp_pos _).le shapeNN)
    _ = _ := by ring

#print axioms sprintTailTerminal_largePrimeCutoff_log
#print axioms sprintTailTerminal_largePrime_fiber_le
#print axioms sprintTailTerminal_largePrime_fiber_sum

end

end UnifiedSievePilot
