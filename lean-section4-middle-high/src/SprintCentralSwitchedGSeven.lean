import ChenSections.MiddleRevisedCentralSelbergG7Approximation
import ChenSections.MiddleRevisedCentralSelbergG7ErrorTail
import ChenSections.MiddleRevisedCentralSelbergHarmonic
import SprintTailSelbergMass
import SprintTailSwitchedRadius

namespace ChenSections.MiddleRevised

open Finset Real ChenSections.LowerRowProof ChenSections.SectionFour.Directed

noncomputable section

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem g7DirectedConstants :
    0.8 * exp (1.18 - (2 / 5) * 17.37) ≤ (8 / 35) * 0.010942 ∧
      exp (-(17.37 : ℝ) / 2) / 0.999 ≤ 0.000170 := by
  let harmonic := expTimes 0.8 (1.18 - (2 / 5) * 17.37)
  let tail := expTimes (1 / 0.999) (-(17.37 : ℚ) / 2)
  have harmonicBound := (harmonic.sound (by decide +kernel)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show harmonic.hi ≤ (8 / 35 : ℚ) * 0.010942 by decide +kernel))
  have tailBound := (tail.sound (by decide +kernel)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show tail.hi ≤ (0.000170 : ℚ) by decide +kernel))
  norm_num at harmonicBound tailBound ⊢
  exact ⟨harmonicBound, by linarith only [tailBound]⟩

private theorem g7TwinTailLoss_le {levelLog offset : ℝ} (minimum : 17.37 ≤ levelLog)
    (offsetUpper : offset ≤ 2.547) :
    (levelLog + offset - 0.010942) / (exp levelLog - 2) ≤ 0.000170 := by
  have exponentLarge : 2000 ≤ exp levelLog := by
    have lower := sum_le_exp_of_nonneg (show 0 ≤ (17.37 : ℝ) by norm_num) 5
    norm_num [sum_range_succ, Nat.factorial] at lower
    exact (show (2000 : ℝ) ≤ exp 17.37 by linarith only [lower]).trans (exp_le_exp.mpr minimum)
  have logNumerator : levelLog + offset - 0.010942 ≤ exp (levelLog / 2) := by
    have lower := sum_le_exp_of_nonneg (show 0 ≤ levelLog / 2 by linarith) 3
    norm_num [sum_range_succ, Nat.factorial] at lower
    have squared := pow_le_pow_left₀ (by norm_num : 0 ≤ (13.37 : ℝ))
      (show 13.37 ≤ levelLog - 4 by linarith only [minimum]) 2
    nlinarith only [lower, squared, offsetUpper]
  calc
    _ ≤ exp (levelLog / 2) / (0.999 * exp levelLog) :=
      div_le_div₀ (exp_pos _).le logNumerator (by positivity) (by linarith only [exponentLarge])
    _ = exp (-(levelLog : ℝ) / 2) / 0.999 := by
      rw [mul_comm (0.999 : ℝ), ← div_div, ← exp_sub]
      congr 2
      ring
    _ ≤ exp (-(17.37 : ℝ) / 2) / 0.999 :=
      div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [minimum])) (by norm_num)
    _ ≤ _ := g7DirectedConstants.2

/-- The shifted Selberg bound follows from the harmonic approximation on
the units modulo 210 and the finite Euler error. -/
theorem centralSwitchedG7Estimate_of_harmonic {length offset : ℝ}
    (levelLowerLog : 17.37 ≤ (19 / 80) * length - 4)
    (offsetLower : 2.54634 ≤ offset) (offsetUpper : offset ≤ 2.547)
    (harmonicApprox : ∀ x : ℝ, 0 < x →
      |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) * (log x + offset)| ≤
        0.8 * x ^ (-(2 / 5) : ℝ)) :
    UpperSwitchSelbergG7Estimate length := by
  let levelLog := (19 / 80 : ℝ) * length - 4
  let level := upperSwitchSelbergLevel length
  let cutoff := (⌊level⌋₊ : ℝ) + 1
  let mass := ∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors, upperSwitchSelbergG7Correction d
  let inverseTwin := 5 / (32 * UpperProduct.infiniteTwinProduct)
  let omitted := 1 / (cutoff - 2)
  have minimum : 17.37 ≤ levelLog := levelLowerLog
  have levelPositive : 0 < level := exp_pos _
  have levelEq : level = exp levelLog := rfl
  have logLevel : log level = levelLog := log_exp _
  have levelLower : 7 ≤ level := by
    rw [levelEq]
    linarith only [add_one_le_exp levelLog, minimum]
  have cutoffOrder : level ≤ cutoff := (Nat.lt_floor_add_one level).le
  have cutoffLower : 2 < cutoff := by linarith only [levelLower, cutoffOrder]
  have omittedNonnegative : 0 ≤ omitted := one_div_nonneg.mpr (by linarith only [cutoffLower])
  have oneLeMass : 1 ≤ mass := by
    dsimp only [mass]
    rw [upperSwitchSelbergG7_correctionMass]
    apply one_le_prod₀
    intro p member
    have primeLower : (7 : ℝ) < p := by exact_mod_cast (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1
    have denomNonnegative : 0 ≤ (p : ℝ) * ((p : ℝ) - 2) :=
      mul_nonneg (by linarith only [primeLower]) (by linarith only [primeLower])
    linarith only [one_div_nonneg.mpr denomNonnegative]
  have massIdentity :
      (8 / 35 : ℝ) * mass = 5 / (32 * UpperProduct.finiteTwinProduct cutoff) :=
    upperSwitchSelbergG7_correctionMass_twin levelLower
  have twinPositive : 0 < UpperProduct.infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have inverseTwinPositive : 0 ≤ inverseTwin :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) twinPositive.le)
  have twinRatio := UpperProduct.twinProduct_ratio cutoff cutoffLower
  have finitePositive : 0 < UpperProduct.finiteTwinProduct cutoff :=
    twinPositive.trans_le ((one_le_div twinPositive).mp twinRatio.1)
  have finiteUpper : UpperProduct.finiteTwinProduct cutoff ≤ UpperProduct.infiniteTwinProduct * (1 + omitted) := by
    have ratio := (div_le_iff₀ twinPositive).mp twinRatio.2
    exact ratio.trans_eq (mul_comm _ _)
  have omittedLe : (1 : ℝ) - omitted ≤ 1 / (1 + omitted) := by
    apply (le_div_iff₀ (by linarith only [omittedNonnegative])).mpr
    nlinarith only [sq_nonneg omitted]
  have massLower : inverseTwin * (1 - omitted) ≤ (8 / 35) * mass := by
    calc
      _ ≤ inverseTwin * (1 / (1 + omitted)) := mul_le_mul_of_nonneg_left omittedLe inverseTwinPositive
      _ = 5 / (32 * (UpperProduct.infiniteTwinProduct * (1 + omitted))) := by
        unfold inverseTwin
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ 5 / (32 * UpperProduct.finiteTwinProduct cutoff) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) finitePositive)
          (mul_le_mul_of_nonneg_left finiteUpper (by norm_num))
      _ = _ := massIdentity.symm
  have remainder := upperSwitchSelbergG7_harmonicApproximation levelPositive harmonicApprox
  have errorProduct :
      (∏ p ∈ upperSwitchSelbergG7PrimeSupport level,
        (1 + (1 / ((p : ℝ) * ((p : ℝ) - 2))) *
          (2 * (p : ℝ) ^ (2 / 5 : ℝ) + (p : ℝ) ^ (4 / 5 : ℝ)))) ≤ exp 1.18 :=
    upperSwitchSelbergG7_errorProduct_le level
  have normalizedError :
      |upperSwitchSelbergDenominator 1 level - (8 / 35) * (levelLog + offset) * mass| ≤
        (8 / 35) * 0.010942 := by
    rw [logLevel] at remainder
    refine remainder.trans ?_
    calc
      _ ≤ 0.8 * level ^ (-(2 / 5) : ℝ) * exp 1.18 :=
        mul_le_mul_of_nonneg_left errorProduct (by positivity)
      _ = 0.8 * exp (1.18 - (2 / 5) * levelLog) := by
        rw [rpow_def_of_pos levelPositive, logLevel, mul_assoc, ← exp_add]
        congr 2
        ring
      _ ≤ 0.8 * exp (1.18 - (2 / 5) * 17.37) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [minimum])) (by norm_num)
      _ ≤ _ := g7DirectedConstants.1
  have leading : (8 / 35) * (levelLog + offset) * mass - (8 / 35) * 0.010942 ≤
      upperSwitchSelbergDenominator 1 level := by
    linarith only [(abs_le.mp normalizedError).1]
  have scaledOffset : (8 / 35) * mass * (levelLog + offset - 0.010942) ≤
      upperSwitchSelbergDenominator 1 level := by
    have charge : (8 / 35 : ℝ) * 0.010942 ≤ (8 / 35) * 0.010942 * mass :=
      le_mul_of_one_le_right (by norm_num) oneLeMass
    nlinarith only [leading, charge]
  have spanNonnegative : 0 ≤ levelLog + offset - 0.010942 := by linarith only [minimum, offsetLower]
  have omittedLoss : omitted * (levelLog + offset - 0.010942) ≤ 0.000170 := by
    have termBound : omitted ≤ 1 / (level - 2) :=
      one_div_le_one_div_of_le (by linarith only [levelLower]) (sub_le_sub_right cutoffOrder _)
    calc
      _ ≤ (1 / (level - 2)) * (levelLog + offset - 0.010942) :=
        mul_le_mul_of_nonneg_right termBound spanNonnegative
      _ = (levelLog + offset - 0.010942) / (exp levelLog - 2) := by
        rw [levelEq]
        ring
      _ ≤ _ := g7TwinTailLoss_le minimum offsetUpper
  have shifted : inverseTwin * (levelLog + 2.535) ≤ upperSwitchSelbergDenominator 1 level := by
    have loss : levelLog + 2.535 ≤ (1 - omitted) * (levelLog + offset - 0.010942) := by
      rw [sub_mul, one_mul]
      linarith only [omittedLoss, offsetLower]
    calc
      _ ≤ inverseTwin * ((1 - omitted) * (levelLog + offset - 0.010942)) :=
        mul_le_mul_of_nonneg_left loss inverseTwinPositive
      _ = (inverseTwin * (1 - omitted)) * (levelLog + offset - 0.010942) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right massLower spanNonnegative).trans scaledOffset
  change inverseTwin * ((19 / 80) * length - 1.465) ≤ upperSwitchSelbergDenominator 1 level
  convert shifted using 1
  dsimp only [levelLog]
  ring

#print axioms centralSwitchedG7Estimate_of_harmonic

end

end ChenSections.MiddleRevised

namespace UnifiedSievePilot

open Real ChenSections ChenSections.MiddleRevised

/-- The actual moving-radius divisor denominator throughout the physical middle range. -/
theorem centralSwitched_actualGSeven_lower {length : ℝ} (lower : 90 ≤ length) :
    let radius := switchedRadius length
    (5 / (32 * UpperProduct.infiniteTwinProduct)) * (log radius + 2.535) ≤
      switchedDivisorMass (switchedEligiblePrimes ⌊radius⌋₊) ⌊radius⌋₊ := by
  intro radius
  let effectiveLength := (80 / 19 : ℝ) * (log radius + 4)
  have radiusLogLower : 17.37 ≤ log radius := by
    dsimp only [radius]
    rw [sprintSwitched_actualRadiusLog]
    linarith only [lower, sprintSwitched_logRadiusLoss_le lower]
  have logRadius : (19 / 80 : ℝ) * effectiveLength - 4 = log radius := by
    unfold effectiveLength
    ring
  have oldRadius : upperSwitchSelbergLevel effectiveLength = radius := by
    unfold upperSwitchSelbergLevel
    rw [logRadius, exp_log (switchedRadius_pos length)]
  have oldShift : (19 / 80 : ℝ) * effectiveLength - 1.465 = log radius + 2.535 := by
    linarith only [logRadius]
  have estimate := centralSwitchedG7Estimate_of_harmonic (logRadius.symm ▸ radiusLogLower)
    upperSwitchSelbergHarmonicOffset_bounds.1 upperSwitchSelbergHarmonicOffset_bounds.2
    (fun _ positive => upperSwitchSelbergCoprimeHarmonic_error positive)
  unfold UpperSwitchSelbergG7Estimate at estimate
  rw [oldRadius, oldShift] at estimate
  exact estimate.trans (sprintTailGSeven_le_divisorMass radius)

#print axioms centralSwitched_actualGSeven_lower

end UnifiedSievePilot
