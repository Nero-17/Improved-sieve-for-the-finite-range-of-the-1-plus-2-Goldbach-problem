import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset Real

def switchedSpectralTaylor (x : ℚ) : ℚ := ∑ n ∈ range 16, x ^ n / (n.factorial : ℚ)

def switchedSpectralTaylorUpper (x : ℚ) : ℚ :=
  switchedSpectralTaylor x + x ^ 16 * 17 / ((Nat.factorial 16 : ℚ) * 16)

theorem switchedExp_scaled {x : ℚ} (nonnegative : 0 ≤ x) (below : x ≤ 32) :
    ((switchedSpectralTaylor (x / 32) ^ 32 : ℚ) : ℝ) ≤ exp (x : ℝ) ∧
      exp (x : ℝ) ≤ ((switchedSpectralTaylorUpper (x / 32) ^ 32 : ℚ) : ℝ) := by
  have lower : 0 ≤ (x : ℝ) / 32 := by positivity
  have upper : (x : ℝ) / 32 ≤ 1 := by
    have xBound : (x : ℝ) ≤ 32 := by exact_mod_cast below
    linarith
  have taylorLower := Real.sum_le_exp_of_nonneg lower 16
  have taylorUpperBound := Real.exp_bound' lower upper (show 0 < (16 : ℕ) by decide)
  have baseLower : 0 ≤ ((switchedSpectralTaylor (x / 32) : ℚ) : ℝ) := by
    unfold switchedSpectralTaylor
    push_cast
    exact Finset.sum_nonneg fun index _ => div_nonneg (pow_nonneg lower index) (by positivity)
  have powerIdentity : exp ((x : ℝ) / 32) ^ 32 = exp (x : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  push_cast
  rw [← powerIdentity]
  constructor
  · apply pow_le_pow_left₀ baseLower _ _
    simpa [switchedSpectralTaylor] using taylorLower
  · apply pow_le_pow_left₀ (exp_pos _).le _ _
    simpa [switchedSpectralTaylorUpper, switchedSpectralTaylor, show (16 : ℝ) + 1 = 17 by norm_num] using taylorUpperBound

/-- A directed interval for a negative exponential, obtained with positive
Taylor sums and just two rational checks. -/
theorem switchedSpectralNegativeExp_interval {x lower upper : ℚ}
    (xNonneg : 0 ≤ x) (xBound : x ≤ 32) (lowerNonneg : 0 ≤ lower) (upperNonneg : 0 ≤ upper)
    (lowerChecked : lower * switchedSpectralTaylorUpper (x / 32) ^ 32 ≤ 1)
    (upperChecked : 1 ≤ upper * switchedSpectralTaylor (x / 32) ^ 32) :
    (lower : ℝ) ≤ exp (-(x : ℝ)) ∧ exp (-(x : ℝ)) ≤ (upper : ℝ) := by
  obtain ⟨lowerExp, upperExp⟩ := switchedExp_scaled xNonneg xBound
  have lhs := (Rat.cast_le (K := ℝ)).mpr lowerChecked
  have rhs := (Rat.cast_le (K := ℝ)).mpr upperChecked
  push_cast at lhs rhs lowerExp upperExp
  rw [Real.exp_neg, ← one_div]
  exact ⟨(le_div_iff₀ (Real.exp_pos _)).mpr
      ((mul_le_mul_of_nonneg_left upperExp (Rat.cast_nonneg.mpr lowerNonneg)).trans lhs),
    (div_le_iff₀ (Real.exp_pos _)).mpr
      (rhs.trans (mul_le_mul_of_nonneg_left lowerExp (Rat.cast_nonneg.mpr upperNonneg)))⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem switchedSpacing_exp_first :
    exp ((77 / 288) * (46.43 : ℝ)) * 0.238 ≤ 58576670594726897 / 10 ^ 12 := by
  have up := (switchedExp_scaled (x := 77 / 288 * 46.43) (by norm_num) (by norm_num)).2
  have checked : switchedSpectralTaylorUpper ((77 / 288 * 46.43) / 32) ^ 32 * (0.238 : ℚ) ≤
      58576670594726897 / 10 ^ 12 := by decide +kernel
  have comparison := (Rat.cast_le (K := ℝ)).mpr checked
  push_cast at comparison
  norm_num at up ⊢
  exact (mul_le_mul_of_nonneg_right up (by norm_num)).trans (by norm_num at comparison ⊢; exact comparison)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem switchedSpacing_exp_second :
    exp ((17 / 48) * (46.43 : ℝ)) * 0.456 ≤ 6316626638342027265 / 10 ^ 12 := by
  have up := (switchedExp_scaled (x := 17 / 48 * 46.43) (by norm_num) (by norm_num)).2
  have checked : switchedSpectralTaylorUpper ((17 / 48 * 46.43) / 32) ^ 32 * (0.456 : ℚ) ≤
      6316626638342027265 / 10 ^ 12 := by decide +kernel
  have comparison := (Rat.cast_le (K := ℝ)).mpr checked
  push_cast at comparison
  norm_num at up ⊢
  exact (mul_le_mul_of_nonneg_right up (by norm_num)).trans (by norm_num at comparison ⊢; exact comparison)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem switchedExp_halfLeft : exp (-(46.43 : ℝ) / 2) ≤ 0.0000000000828 := by
  have lower := (switchedExp_scaled (x := 46.43 / 2) (by norm_num) (by norm_num)).1
  have checked : (1 : ℚ) / 0.0000000000828 ≤ switchedSpectralTaylor ((46.43 / 2) / 32) ^ 32 := by decide +kernel
  have comparison := (Rat.cast_le (K := ℝ)).mpr checked
  push_cast at comparison
  norm_num at lower comparison ⊢
  have expBound := comparison.trans lower
  rw [Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  have adjusted := mul_le_mul_of_nonneg_left expBound (show 0 ≤ (207 / 2500000000000 : ℝ) by norm_num)
  norm_num at adjusted ⊢
  exact adjusted

/-- The all-active short Euler product through 79 with the head canceled. -/
def switchedSpectralEuler79 : ℚ := 4396367800451619490018145625 / 8342514633633214287052800000

/-- The two scalar normalization bounds for the frozen two-short-window price. -/
theorem switchedSpectralPrefactorCaps :
    3 * (46.43 : ℝ) * 0.25457 / (2 * (switchedSpectralEuler79 : ℝ) * (2.14905 : ℝ) ^ 2) *
      exp (-(46.43 : ℝ) / 2) * √(1.0499685558494 : ℝ) *
      (1 - 1 / (77 * (2.14905 : ℝ)))⁻¹ ^ 2 ≤ 627 / 10 ^ 12 ∧
    3 * (46.43 : ℝ) * 0.25457 / (2 * (switchedSpectralEuler79 : ℝ) * (2.14905 : ℝ) ^ 2) *
      exp (-(46.43 : ℝ) / 2) * √(0.2831673914306 : ℝ) ≤ 322 / 10 ^ 12 := by
  have firstRoot : √(1.0499685558494 : ℝ) ≤ 1.025 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have secondRoot : √(0.2831673914306 : ℝ) ≤ 0.533 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have basePositive : 0 ≤ 3 * (46.43 : ℝ) * 0.25457 /
      (2 * (switchedSpectralEuler79 : ℝ) * (2.14905 : ℝ) ^ 2) := by norm_num [switchedSpectralEuler79]
  have baseBound := mul_le_mul_of_nonneg_left switchedExp_halfLeft basePositive
  constructor
  · have charge := mul_le_mul baseBound firstRoot (Real.sqrt_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right charge (sq_nonneg _)).trans ?_
    norm_num [switchedSpectralEuler79]
  · refine (mul_le_mul baseBound secondRoot (Real.sqrt_nonneg _) (by positivity)).trans ?_
    norm_num [switchedSpectralEuler79]

#print axioms switchedSpacing_exp_first
#print axioms switchedSpacing_exp_second
#print axioms switchedSpectralPrefactorCaps

end UnifiedSievePilot
