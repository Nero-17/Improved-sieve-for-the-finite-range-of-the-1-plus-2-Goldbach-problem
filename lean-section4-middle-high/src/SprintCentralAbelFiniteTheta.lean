import PilotFinitePsiBillion

namespace UnifiedSievePilot

open Real

private theorem centralFinite_rpow_anchor (base : ℝ) (degree : ℕ)
    (nonnegative : 0 ≤ base) (degreePositive : degree ≠ 0) :
    (base ^ degree) ^ ((degree : ℝ)⁻¹) = base := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonnegative,
    mul_inv_cancel₀ (by exact_mod_cast degreePositive), Real.rpow_one]

/-- Signed finite theta estimates down to the end of the directed prefix
certificate. The negative upper bound uses the square and cube terms of ψ−θ. -/
theorem centralAbel_finite_theta {x : ℝ} (lower : 592900 ≤ x) (upper : x ≤ 10^9) :
    x - Chebyshev.theta x ≤ 2.002 * sqrt x ∧
      Chebyshev.theta x - x ≤ -(0.19 * sqrt x) := by
  have aboveOne : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 592900).trans lower
  have positive : 0 < x := zero_lt_one.trans_le aboveOne
  have squareRoot : x ^ ((2 : ℝ)⁻¹) = sqrt x := by rw [sqrt_eq_rpow, one_div]
  have cubeRootSq : sqrt (x ^ ((3 : ℝ)⁻¹)) = x ^ ((6 : ℝ)⁻¹) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul positive.le]
    congr 1
    norm_num
  have sixToThree : (x ^ ((6 : ℝ)⁻¹)) ^ 2 = x ^ ((3 : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul positive.le]
    congr 1
    norm_num
  have rootProduct : sqrt x = x ^ ((6 : ℝ)⁻¹) * x ^ ((3 : ℝ)⁻¹) := by
    rw [← squareRoot, ← Real.rpow_add positive]
    congr 1
    norm_num
  have rootLower : 770 ≤ sqrt x := (le_sqrt (by norm_num) positive.le).2 (by norm_num; exact lower)
  have nestedLower : 27 ≤ sqrt (sqrt x) := (le_sqrt (by norm_num) (sqrt_nonneg x)).2
    ((by norm_num : (27 : ℝ)^2 ≤ 770).trans rootLower)
  have nestedSmall : 27 * sqrt (sqrt x) ≤ sqrt x := by
    have scaled := mul_le_mul_of_nonneg_right nestedLower (sqrt_nonneg (sqrt x))
    nlinarith only [scaled, sq_sqrt (sqrt_nonneg x)]
  have sixthLower : (9 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
    have compared := Real.rpow_le_rpow (by norm_num : 0 ≤ (9 : ℝ)^6)
      ((by norm_num : (9 : ℝ)^6 ≤ 592900).trans lower) (by norm_num : 0 ≤ (6 : ℝ)⁻¹)
    have anchored : ((9 : ℝ)^6)^((6 : ℝ)⁻¹) = 9 := by
      simpa only [Nat.cast_ofNat] using centralFinite_rpow_anchor 9 6 (by norm_num) (by norm_num)
    rwa [anchored] at compared
  have sixthUpper : x ^ ((6 : ℝ)⁻¹) ≤ 32 := by
    have compared := Real.rpow_le_rpow positive.le
      (upper.trans (by norm_num : (10 : ℝ)^9 ≤ (32 : ℝ)^6)) (by norm_num : 0 ≤ (6 : ℝ)⁻¹)
    have anchored : ((32 : ℝ)^6)^((6 : ℝ)⁻¹) = 32 := by
      simpa only [Nat.cast_ofNat] using centralFinite_rpow_anchor 32 6 (by norm_num) (by norm_num)
    rwa [anchored] at compared
  have cubeLower : 81 ≤ x ^ ((3 : ℝ)⁻¹) := by
    rw [← sixToThree]
    exact (by norm_num : (81 : ℝ) ≤ 9^2).trans
      (pow_le_pow_left₀ (by norm_num) sixthLower 2)
  have cubeSmall : 9 * x ^ ((3 : ℝ)⁻¹) ≤ sqrt x := by
    rw [rootProduct]
    exact mul_le_mul_of_nonneg_right sixthLower (rpow_nonneg positive.le _)
  have sixthSmall : 81 * x ^ ((6 : ℝ)⁻¹) ≤ sqrt x := by
    rw [rootProduct, mul_comm (81 : ℝ)]
    exact mul_le_mul_of_nonneg_left cubeLower (rpow_nonneg positive.le _)
  have cubeNotTooSmall : sqrt x ≤ 32 * x ^ ((3 : ℝ)⁻¹) := by
    rw [rootProduct]
    exact mul_le_mul_of_nonneg_right sixthUpper (rpow_nonneg positive.le _)
  have cubeErrorSmall : 9 * sqrt (x ^ ((3 : ℝ)⁻¹)) ≤ x ^ ((3 : ℝ)⁻¹) := by
    rw [cubeRootSq, ← sixToThree]
    nlinarith only [mul_le_mul_of_nonneg_right sixthLower (rpow_nonneg positive.le ((6 : ℝ)⁻¹))]
  have fifthSmall : 36 * x ^ ((5 : ℝ)⁻¹) ≤ sqrt x := by
    have seventhLower : (6 : ℝ) ≤ x ^ ((7 : ℝ)⁻¹) := by
      have compared := Real.rpow_le_rpow (by norm_num : 0 ≤ (6 : ℝ)^7)
        ((by norm_num : (6 : ℝ)^7 ≤ 592900).trans lower) (by norm_num : 0 ≤ (7 : ℝ)⁻¹)
      have anchored : ((6 : ℝ)^7)^((7 : ℝ)⁻¹) = 6 := by
        simpa only [Nat.cast_ofNat] using centralFinite_rpow_anchor 6 7 (by norm_num) (by norm_num)
      rwa [anchored] at compared
    have ratio : 36 ≤ x ^ ((3 : ℝ) / 10) := by
      have squared := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) seventhLower 2
      have squaredRoot : (x ^ ((7 : ℝ)⁻¹)) ^ 2 = x ^ (((7 : ℝ)⁻¹) * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul positive.le]
        norm_num
      rw [squaredRoot] at squared
      exact (by norm_num : (36 : ℝ) ≤ 6^2).trans
        (squared.trans (rpow_le_rpow_of_exponent_le aboveOne (by norm_num)))
    rw [← squareRoot, show (2 : ℝ)⁻¹ = (3 : ℝ) / 10 + (5 : ℝ)⁻¹ by norm_num,
      Real.rpow_add positive]
    exact mul_le_mul_of_nonneg_right ratio (rpow_nonneg positive.le _)
  have fifthLarge : 8 < x ^ ((5 : ℝ)⁻¹) := by
    exact (by norm_num : (8 : ℝ) < 9).trans_le
      (sixthLower.trans (rpow_le_rpow_of_exponent_le aboveOne (by norm_num)))
  have fifthNestedSmall : 81 * sqrt (x ^ ((5 : ℝ)⁻¹)) ≤ sqrt x := by
    have order := sqrt_le_sqrt (rpow_le_rpow_of_exponent_le aboveOne
      (by norm_num : (5 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹))
    rw [cubeRootSq] at order
    exact (mul_le_mul_of_nonneg_left order (by norm_num)).trans sixthSmall
  have powerUpper {exponent : ℝ} (exponentLe : exponent ≤ 1) : x ^ exponent ≤ 10^9 := by
    exact ((rpow_le_rpow_of_exponent_le aboveOne exponentLe).trans_eq (rpow_one x)).trans upper
  have psi := abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
    ((by norm_num : (1500 : ℝ) ≤ 592900).trans lower) upper)
  have psiSquare := abs_le.mp (PsiFinite.psi_abs_sub_le_sqrt_to_one_billion
    ((by norm_num : (8 : ℝ) < 770).trans_le rootLower) (squareRoot ▸ powerUpper (by norm_num : (2 : ℝ)⁻¹ ≤ 1)))
  have psiCube := abs_le.mp (PsiFinite.psi_abs_sub_le_sqrt_to_one_billion
    ((by norm_num : (8 : ℝ) < 81).trans_le cubeLower) (powerUpper (by norm_num : (3 : ℝ)⁻¹ ≤ 1)))
  have psiFifth := abs_le.mp (PsiFinite.psi_abs_sub_le_sqrt_to_one_billion
    fifthLarge (powerUpper (by norm_num : (5 : ℝ)⁻¹ ≤ 1)))
  have powersUpper := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have powersLower := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi positive.le
  rw [squareRoot] at powersUpper powersLower
  rw [cubeRootSq] at psiCube
  have powerNonneg := Chebyshev.psi_nonneg (x ^ ((7 : ℝ)⁻¹))
  have cubeErrorSmall' : 9 * x ^ ((6 : ℝ)⁻¹) ≤ x ^ ((3 : ℝ)⁻¹) := by
    simpa only [cubeRootSq] using cubeErrorSmall
  constructor <;> linarith only [psi.1, psi.2, psiSquare.1, psiSquare.2, psiCube.1, psiCube.2, psiFifth.2,
    powersUpper, powersLower, powerNonneg, nestedSmall, cubeSmall, sixthSmall, fifthSmall,
    fifthNestedSmall, cubeNotTooSmall, cubeErrorSmall', sqrt_nonneg x]

#print axioms centralAbel_finite_theta

end UnifiedSievePilot
