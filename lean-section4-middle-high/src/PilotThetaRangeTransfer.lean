import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace ChenSections.MiddleRevised

open Real

/-- Transfer the two finite psi enclosures to the lower theta bound for the long columns. -/
theorem theta_lower_of_psi_to_one_billion {x : ℝ} (lower : 2500000 ≤ x) (upper : x ≤ 10^9)
    (psiSharp : ∀ y : ℝ, 1500 ≤ y → y ≤ 10^9 → |Chebyshev.psi y - y| ≤ (4 / 5) * sqrt y)
    (psiCoarse : ∀ y : ℝ, 8 < y → y ≤ 10^9 → |Chebyshev.psi y - y| ≤ sqrt y) :
    x - 1.95 * sqrt x ≤ Chebyshev.theta x := by
  have positive : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have squareRoot : x ^ ((2 : ℝ)⁻¹) = sqrt x := by rw [sqrt_eq_rpow]; norm_num
  have sixthRoot : (11 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 11) positive.le (by norm_num)).2
    exact (show (11 : ℝ) ^ (6 : ℝ) ≤ 2500000 by norm_num [rpow_natCast]).trans lower
  have cubeRoot : x ^ ((3 : ℝ)⁻¹) ≤ sqrt x / 11 := by
    have product := mul_le_mul_of_nonneg_left sixthRoot (rpow_nonneg positive.le ((3 : ℝ)⁻¹))
    rw [← rpow_add positive, show (3 : ℝ)⁻¹ + (6 : ℝ)⁻¹ = 1 / 2 by norm_num, ← sqrt_eq_rpow] at product
    linarith only [product]
  have powerLower : (80 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
    apply (rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 80) (rpow_nonneg positive.le _)
      (by norm_num : (0 : ℝ) < 10)).mp
    rw [← rpow_mul positive.le, show (3 / 10 : ℝ) * 10 = 3 by norm_num]
    change (80 : ℝ) ^ ((10 : ℕ) : ℝ) ≤ x ^ ((3 : ℕ) : ℝ)
    rw [rpow_natCast, rpow_natCast]
    exact (show (80 : ℝ)^10 ≤ (2500000 : ℝ)^3 by norm_num).trans (by gcongr)
  have fifthRoot : x ^ ((5 : ℝ)⁻¹) ≤ sqrt x / 80 := by
    have product := mul_le_mul_of_nonneg_left powerLower (rpow_nonneg positive.le ((5 : ℝ)⁻¹))
    rw [← rpow_add positive, show (5 : ℝ)⁻¹ + 3 / 10 = 1 / 2 by norm_num, ← sqrt_eq_rpow] at product
    linarith only [product]
  have rootLimit : sqrt x ≤ 10^9 := by
    calc
      sqrt x ≤ sqrt ((100000 : ℝ)^2) := sqrt_le_sqrt (by norm_num at upper ⊢; linarith)
      _ = 100000 := sqrt_sq (by norm_num)
      _ ≤ 10^9 := by norm_num
  have minimumSquareRoot : 1500 ≤ sqrt x :=
    (le_sqrt (by norm_num) positive.le).2 (by norm_num; linarith)
  have minimumCubeRoot : (100 : ℝ) ≤ x ^ ((3 : ℝ)⁻¹) := by
    apply (le_rpow_inv_iff_of_pos (by norm_num) positive.le (by norm_num)).2
    exact (show (100 : ℝ) ^ (3 : ℝ) ≤ 2500000 by norm_num [rpow_natCast]).trans lower
  have minimumFifthRoot : (16 : ℝ) ≤ x ^ ((5 : ℝ)⁻¹) := by
    apply (le_rpow_inv_iff_of_pos (by norm_num) positive.le (by norm_num)).2
    exact (show (16 : ℝ) ^ (5 : ℝ) ≤ 2500000 by norm_num [rpow_natCast]).trans lower
  have error_over_root {y r : ℝ} (rNonneg : 0 ≤ r) (yNonneg : 0 ≤ y) (square : r^2 ≤ y) :
      r * sqrt y ≤ y := by
    have root := (le_sqrt rNonneg yNonneg).2 square
    nlinarith only [mul_le_mul_of_nonneg_right root (sqrt_nonneg y), sq_sqrt yNonneg]
  have psi2 : Chebyshev.psi (sqrt x) ≤ 1.025 * sqrt x := by
    have finite := (abs_le.mp (psiSharp _ minimumSquareRoot rootLimit)).2
    have error := error_over_root (y := sqrt x) (r := 32) (by norm_num) (by positivity)
      (by norm_num; linarith)
    linarith only [finite, error]
  have psi3 : Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) ≤ 1.1 * x ^ ((3 : ℝ)⁻¹) := by
    have cutoff := (rpow_le_rpow_of_exponent_le one (by norm_num : (3 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹)).trans
      (by simpa only [squareRoot] using rootLimit)
    have finite := (abs_le.mp (psiCoarse _ (by linarith) cutoff)).2
    have error := error_over_root (y := x ^ ((3 : ℝ)⁻¹)) (r := 10) (by norm_num) (by positivity)
      (by norm_num; simpa only [one_div] using minimumCubeRoot)
    linarith only [finite, error]
  have psi5 : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ 1.25 * x ^ ((5 : ℝ)⁻¹) := by
    have cutoff := (rpow_le_rpow_of_exponent_le one (by norm_num : (5 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹)).trans
      (by simpa only [squareRoot] using rootLimit)
    have finite := (abs_le.mp (psiCoarse _ (by linarith) cutoff)).2
    have error := error_over_root (y := x ^ ((5 : ℝ)⁻¹)) (r := 4) (by norm_num) (by positivity)
      (by norm_num; simpa only [one_div] using minimumFifthRoot)
    linarith only [finite, error]
  have psiLower := (abs_le.mp (psiSharp x (by linarith) upper)).1
  have difference := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [squareRoot] at difference
  linarith only [psiLower, difference, psi2,
    psi3.trans (mul_le_mul_of_nonneg_left cubeRoot (by norm_num : (0 : ℝ) ≤ 1.1)),
    psi5.trans (mul_le_mul_of_nonneg_left fifthRoot (by norm_num : (0 : ℝ) ≤ 1.25)), sqrt_nonneg x]

/-- The signed finite θ error from the two ψ enclosures on the same clamped range. -/
theorem theta_signed_of_psi_to_one_billion {x : ℝ} (lower : 2500000 ≤ x) (upper : x ≤ 10^9)
    (psiSharp : ∀ y : ℝ, 1500 ≤ y → y ≤ 10^9 →
      |Chebyshev.psi y - y| ≤ (4 / 5) * sqrt y)
    (psiCoarse : ∀ y : ℝ, 8 < y → y ≤ 10^9 →
      |Chebyshev.psi y - y| ≤ sqrt y) :
    0 ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.95 * sqrt x := by
  have nonnegative : 0 ≤ x := by linarith
  have rootNonnegative := sqrt_nonneg x
  have rootLower : 1500 ≤ sqrt x :=
    (le_sqrt (by norm_num) nonnegative).2 (by norm_num; linarith)
  have rootUpper : sqrt x ≤ 10^9 := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, ?_⟩
    norm_num at upper ⊢
    linarith
  have nestedRootLower : 4 ≤ sqrt (sqrt x) :=
    (le_sqrt (by norm_num) rootNonnegative).2 (by norm_num; linarith)
  have relativeError : (4 / 5) * sqrt (sqrt x) ≤ (1 / 5) * sqrt x := by
    nlinarith only [mul_le_mul_of_nonneg_right nestedRootLower (sqrt_nonneg (sqrt x)),
      sq_sqrt rootNonnegative]
  have primePowers := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi nonnegative
  rw [show x ^ (2 : ℝ)⁻¹ = sqrt x by rw [sqrt_eq_rpow]; norm_num] at primePowers
  have psiUpper := (abs_le.mp (psiSharp x (by linarith) upper)).2
  have psiRootLower := (abs_le.mp (psiSharp (sqrt x) rootLower rootUpper)).1
  have lowerTheta := theta_lower_of_psi_to_one_billion lower upper psiSharp psiCoarse
  constructor
  · linarith only [primePowers, psiUpper, psiRootLower, relativeError,
      Chebyshev.psi_nonneg (x ^ (3 : ℝ)⁻¹), Chebyshev.psi_nonneg (x ^ (7 : ℝ)⁻¹)]
  · linarith only [lowerTheta]

private theorem twelfth_power_decomposition {x : ℝ} (nonnegative : 0 ≤ x) :
    ∃ a : ℝ, 0 ≤ a ∧ x = a ^ 12 ∧ x ^ (2 : ℝ)⁻¹ = a ^ 6 ∧ x ^ (3 : ℝ)⁻¹ = a ^ 4 := by
  refine ⟨x ^ ((1 : ℝ) / 12), by positivity, ?_, ?_, ?_⟩ <;>
  · rw [← Real.rpow_natCast, ← Real.rpow_mul nonnegative]
    norm_num

/-- Uniform prime-power correction using the finite upper ψ estimates at the square and cube roots. -/
theorem theta_prime_power_correction_high {x : ℝ} (lower : 10^9 ≤ x) (upper : x ≤ 10^12)
    (psiFinite : ∀ y : ℝ, 1000 ≤ y → y ≤ 10^6 → Chebyshev.psi y ≤ y + sqrt y) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.071 * sqrt x := by
  obtain ⟨a, aNonnegative, xPower, squareRoot, cubeRoot⟩ :=
    twelfth_power_decomposition (show 0 ≤ x by linarith)
  have aSquared : 31.62 ≤ a ^ 2 := by
    by_contra! smaller
    have raised := pow_lt_pow_left₀ smaller (sq_nonneg a) (by norm_num : 6 ≠ 0)
    rw [← pow_mul] at raised
    norm_num at raised
    linarith only [raised, xPower, lower]
  have aCubed : 177.8 ≤ a ^ 3 := by
    by_contra! smaller
    have raised := pow_lt_pow_left₀ smaller (pow_nonneg aNonnegative 3) (by norm_num : 4 ≠ 0)
    rw [← pow_mul] at raised
    norm_num at raised
    linarith only [raised, xPower, lower]
  have fourthLower : 1000 ≤ a ^ 4 := by
    by_contra! smaller
    have raised := pow_lt_pow_left₀ smaller (pow_nonneg aNonnegative 4) (by norm_num : 3 ≠ 0)
    rw [← pow_mul] at raised
    norm_num at raised
    linarith only [raised, xPower, lower]
  have fourthUpper : a ^ 4 ≤ 10^6 := by
    by_contra! larger
    have raised := pow_lt_pow_left₀ larger (by norm_num : (0 : ℝ) ≤ 10^6) (by norm_num : 3 ≠ 0)
    rw [← pow_mul] at raised
    norm_num at raised
    linarith only [raised, xPower, upper]
  have sixthLower : 1000 ≤ a ^ 6 := by
    have raised := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 177.8) aCubed 2
    rw [← pow_mul] at raised
    norm_num at raised
    linarith
  have sixthUpper : a ^ 6 ≤ 10^6 := by
    by_contra! larger
    have raised := pow_lt_pow_left₀ larger (by norm_num : (0 : ℝ) ≤ 10^6) (by norm_num : 2 ≠ 0)
    rw [← pow_mul] at raised
    norm_num at raised
    linarith only [raised, xPower, upper]
  have sqrtX : sqrt x = a ^ 6 := by
    rw [xPower, show a ^ 12 = (a ^ 6)^2 by ring, sqrt_sq (pow_nonneg aNonnegative 6)]
  have sqrtSixth : sqrt (a ^ 6) = a ^ 3 := by
    rw [show a ^ 6 = (a ^ 3)^2 by ring, sqrt_sq (pow_nonneg aNonnegative 3)]
  have sqrtFourth : sqrt (a ^ 4) = a ^ 2 := by
    rw [show a ^ 4 = (a ^ 2)^2 by ring, sqrt_sq (sq_nonneg a)]
  have psiSquare := psiFinite (a ^ 6) sixthLower sixthUpper
  have psiCube := psiFinite (a ^ 4) fourthLower fourthUpper
  rw [sqrtSixth] at psiSquare
  rw [sqrtFourth] at psiCube
  have psiFifth : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ Chebyshev.psi (a ^ 4) := by
    rw [← cubeRoot]
    exact Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have thirdCharge : a ^ 3 ≤ 0.00563 * a ^ 6 := by
    have scaled := mul_le_mul_of_nonneg_right aCubed (pow_nonneg aNonnegative 3)
    rw [show a ^ 3 * a ^ 3 = a ^ 6 by ring] at scaled
    linarith only [scaled, pow_nonneg aNonnegative 3]
  have fourthCharge : 2 * a ^ 4 ≤ 0.06326 * a ^ 6 := by
    have scaled := mul_le_mul_of_nonneg_right aSquared (pow_nonneg aNonnegative 4)
    rw [show a ^ 2 * a ^ 4 = a ^ 6 by ring] at scaled
    linarith only [scaled, pow_nonneg aNonnegative 4]
  have squareCharge : 2 * a ^ 2 ≤ 0.002 * a ^ 6 := by
    have scaled := mul_le_mul_of_nonneg_right fourthLower (sq_nonneg a)
    rw [show a ^ 4 * a ^ 2 = a ^ 6 by ring] at scaled
    linarith only [scaled]
  have primePowers := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [squareRoot, cubeRoot] at primePowers
  rw [sqrtX]
  linarith only [primePowers, psiSquare, psiCube, psiFifth, thirdCharge, fourthCharge,
    squareCharge, pow_nonneg aNonnegative 6]

/-- The high-range θ bound from explicit ψ and the finite inputs at prime powers. -/
theorem theta_sharp_high_to_one_trillion {x : ℝ} (lower : 10^9 ≤ x) (upper : x ≤ 10^12)
    (psiExplicit : |Chebyshev.psi x - x| ≤ sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64))
    (psiFinite : ∀ y : ℝ, 1000 ≤ y → y ≤ 10^6 → Chebyshev.psi y ≤ y + sqrt y) :
    |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π) := by
  have primePowers := theta_prime_power_correction_high lower upper psiFinite
  have combined : |Chebyshev.theta x - x| ≤ sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 5.711) := by
    rw [show sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 5.711) =
      sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64) + 1.071 * sqrt x by ring]
    rw [abs_le] at psiExplicit ⊢
    constructor <;> linarith only [psiExplicit.1, psiExplicit.2, primePowers,
      Chebyshev.theta_le_psi x, sqrt_nonneg x]
  have logLower : (29 : ℝ) * 0.6931 ≤ log x := by
    have bound := log_le_log (by norm_num : (0 : ℝ) < 2^29)
      (show (2 : ℝ)^29 ≤ x by norm_num; linarith)
    rw [Real.log_pow] at bound
    norm_num at bound
    linarith [Real.log_two_gt_d9]
  refine combined.trans ?_
  rw [show sqrt x * log x ^ 2 / (8 * π) = sqrt x * (log x ^ 2 / (8 * π)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [logLower]) (sqrt_nonneg x)

#print axioms theta_signed_of_psi_to_one_billion
#print axioms theta_prime_power_correction_high
#print axioms theta_sharp_high_to_one_trillion

end ChenSections.MiddleRevised
