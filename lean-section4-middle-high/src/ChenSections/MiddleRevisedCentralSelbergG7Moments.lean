import ChenSections.MiddleRevisedCentralSelbergG7Finite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

private theorem correction_at_first_two {p : ℕ} {level : ℝ}
    (member : p ∈ upperSwitchSelbergG7PrimeSupport level) :
    upperSwitchSelbergG7Correction p = 2 / ((p : ℝ) * ((p : ℝ) - 2)) ∧
      upperSwitchSelbergG7Correction (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  obtain ⟨prime, good, _⟩ := mem_upperSwitchSelbergG7PrimeSupport.mp member
  constructor
  · simpa [good] using upperSwitchSelbergG7Correction_prime_pow prime 0
  · simpa [good] using upperSwitchSelbergG7Correction_prime_pow prime 1

private def correctionExponential (parameter : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => upperSwitchSelbergG7Correction d * exp (parameter * log (d : ℝ)), by simp⟩

private theorem correctionExponential_multiplicative (parameter : ℝ) :
    (correctionExponential parameter).IsMultiplicative := by
  refine ⟨by simp [correctionExponential, upperSwitchSelbergG7Correction_multiplicative.map_one], ?_⟩
  intro first second coprime
  by_cases firstZero : first = 0
  · simp [firstZero]
  by_cases secondZero : second = 0
  · simp [secondZero]
  change upperSwitchSelbergG7Correction (first * second) * exp (parameter * log ((first * second : ℕ) : ℝ)) =
    upperSwitchSelbergG7Correction first * exp (parameter * log (first : ℝ)) *
      (upperSwitchSelbergG7Correction second * exp (parameter * log (second : ℝ)))
  rw [upperSwitchSelbergG7Correction_multiplicative.map_mul_of_coprime coprime, Nat.cast_mul,
    log_mul (by exact_mod_cast firstZero) (by exact_mod_cast secondZero), mul_add, exp_add]
  ring

private theorem correctionExponential_hasDerivAt (d : ℕ) :
    HasDerivAt (fun parameter => correctionExponential parameter d)
      (upperSwitchSelbergG7Correction d * log (d : ℝ)) 0 := by
  have derivative := ((hasDerivAt_id (0 : ℝ)).mul_const (log (d : ℝ))).exp
  simpa [correctionExponential] using derivative.const_mul (upperSwitchSelbergG7Correction d)

private theorem localCorrection_hasDerivAt_zero {p : ℕ} {level : ℝ}
    (member : p ∈ upperSwitchSelbergG7PrimeSupport level) :
    HasDerivAt (fun parameter => ∑ power ∈ range 3, correctionExponential parameter (p ^ power)) 0 0 := by
  have derivative := HasDerivAt.fun_sum (u := range 3) (fun power _ => correctionExponential_hasDerivAt (p ^ power))
  obtain ⟨first, second⟩ := correction_at_first_two member
  have logSquare : log ((p ^ 2 : ℕ) : ℝ) = 2 * log (p : ℝ) := by
    rw [Nat.cast_pow, log_pow]
    norm_num
  have cancellation :
      (∑ power ∈ range 3, upperSwitchSelbergG7Correction (p ^ power) * log ((p ^ power : ℕ) : ℝ)) = 0 := by
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, Nat.cast_one, log_one,
      first, second, logSquare, mul_zero, zero_add]
    ring
  rw [cancellation] at derivative
  exact derivative

/-- The first logarithmic moment of the finite Euler correction is exactly zero. -/
theorem upperSwitchSelbergG7_correctionLogMoment (level : ℝ) :
    (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors,
      upperSwitchSelbergG7Correction d * log (d : ℝ)) = 0 := by
  have sumDerivative := HasDerivAt.fun_sum (u := (upperSwitchSelbergG7SupportModulus level).divisors)
    (fun d _ => correctionExponential_hasDerivAt d)
  have productDerivative :
      HasDerivAt (fun parameter => ∏ p ∈ upperSwitchSelbergG7PrimeSupport level,
        ∑ power ∈ range 3, correctionExponential parameter (p ^ power)) 0 0 := by
    classical
    simpa using HasDerivAt.fun_finsetProd (u := upperSwitchSelbergG7PrimeSupport level)
      (fun p member => localCorrection_hasDerivAt_zero member)
  have functionsEqual :
      (fun parameter => ∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors,
        correctionExponential parameter d) =
        (fun parameter => ∏ p ∈ upperSwitchSelbergG7PrimeSupport level,
          ∑ power ∈ range 3, correctionExponential parameter (p ^ power)) := by
    funext parameter
    exact upperSwitchSelbergG7_sum_divisors (correctionExponential_multiplicative parameter) level
  rw [functionsEqual] at sumDerivative
  exact sumDerivative.unique productDerivative

private def correctionAbsoluteRpow : ArithmeticFunction ℝ :=
  ⟨fun d => |upperSwitchSelbergG7Correction d| * (d : ℝ) ^ (2 / 5 : ℝ), by simp⟩

private theorem correctionAbsoluteRpow_multiplicative : correctionAbsoluteRpow.IsMultiplicative := by
  refine ⟨by simp [correctionAbsoluteRpow, upperSwitchSelbergG7Correction_multiplicative.map_one], ?_⟩
  intro first second coprime
  change |upperSwitchSelbergG7Correction (first * second)| * ((first * second : ℕ) : ℝ) ^ (2 / 5 : ℝ) =
    |upperSwitchSelbergG7Correction first| * (first : ℝ) ^ (2 / 5 : ℝ) *
      (|upperSwitchSelbergG7Correction second| * (second : ℝ) ^ (2 / 5 : ℝ))
  rw [upperSwitchSelbergG7Correction_multiplicative.map_mul_of_coprime coprime, abs_mul, Nat.cast_mul,
    mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

/-- The absolute moment for the error in the harmonic approximation. -/
theorem upperSwitchSelbergG7_correctionErrorMass (level : ℝ) :
    (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors,
      |upperSwitchSelbergG7Correction d| * (d : ℝ) ^ (2 / 5 : ℝ)) =
      ∏ p ∈ upperSwitchSelbergG7PrimeSupport level,
        (1 + (1 / ((p : ℝ) * ((p : ℝ) - 2))) *
          (2 * (p : ℝ) ^ (2 / 5 : ℝ) + (p : ℝ) ^ (4 / 5 : ℝ))) := by
  change (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors, correctionAbsoluteRpow d) = _
  rw [upperSwitchSelbergG7_sum_divisors correctionAbsoluteRpow_multiplicative]
  apply prod_congr rfl
  intro p member
  obtain ⟨first, second⟩ := correction_at_first_two member
  have lower : (7 : ℝ) < p := by
    exact_mod_cast (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1
  have denominatorPositive : 0 < (p : ℝ) * ((p : ℝ) - 2) :=
    mul_pos (by linarith) (by linarith)
  have squarePower : ((p ^ 2 : ℕ) : ℝ) ^ (2 / 5 : ℝ) = (p : ℝ) ^ (4 / 5 : ℝ) := by
    rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p)]
    norm_num
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, correctionAbsoluteRpow,
    ArithmeticFunction.coe_mk, upperSwitchSelbergG7Correction_multiplicative.map_one,
    Nat.cast_one, one_rpow, abs_one, mul_one, zero_add, first, second, squarePower,
    abs_div, abs_of_pos denominatorPositive, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

#print axioms upperSwitchSelbergG7_correctionLogMoment
#print axioms upperSwitchSelbergG7_correctionErrorMass

end

end ChenSections.MiddleRevised
