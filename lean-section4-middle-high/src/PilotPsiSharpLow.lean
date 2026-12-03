import Mathlib

namespace Schoenfeld

open Real Chebyshev

private lemma log_sq_le_low {x w : ℝ} (hx : 1 ≤ x) (hw : 0 ≤ w) (hwx : w ^ 4 = x) :
    Real.log x ^ 2 ≤ 64 * w := by
  set v := √w with hv
  have hv2 : v ^ 2 = w := Real.sq_sqrt hw
  have hwPositive : 0 < w := by
    by_contra! nonpositive
    have : w = 0 := le_antisymm nonpositive hw
    rw [this] at hwx
    norm_num at hwx
    linarith
  have hvPositive : 0 < v := Real.sqrt_pos.mpr hwPositive
  have logarithm : Real.log x = 8 * Real.log v := by
    rw [← hwx, ← hv2, ← pow_mul, Real.log_pow]
    push_cast
    ring
  have logarithmUpper : Real.log x ≤ 8 * v := by
    rw [logarithm]
    linarith [Real.log_le_sub_one_of_pos hvPositive]
  calc
    Real.log x ^ 2 ≤ (8 * v) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hx) logarithmUpper 2
    _ = 64 * w := by rw [← hv2]; ring

/-- `2 q(u/2 − 1.0395) ≤ u²/(8π) − 0.2985 u + 1.76`. -/
private lemma quad_bound_low (hk1 : 1.8371 < Real.log (2 * π)) (hk2 : Real.log (2 * π) < 1.8650)
    {u ℓ : ℝ} (hu : 0 ≤ u) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ u / 2 - 1.0395) :
    2 * (ℓ ^ 2 / (4 * π) + (1 - Real.log (2 * π)) / (2 * π) * ℓ + 0.65)
      ≤ u ^ 2 / (8 * π) - 0.2985 * u + 1.76 := by
  have hp := Real.pi_gt_d4
  have hp' := Real.pi_lt_d4
  have hpi : 0 < π := Real.pi_pos
  generalize Real.log (2 * π) = k at hk1 hk2 ⊢
  set m := u / 2 - 1.0395
  have hmono : ℓ ^ 2 + 2 * (1 - k) * ℓ ≤ m ^ 2 + 2 * (1 - k) * m := by
    nlinarith
  rw [← sub_nonneg]
  have e : u ^ 2 / (8 * π) - 0.2985 * u + 1.76 - 2 * (ℓ ^ 2 / (4 * π) + (1 - k) / (2 * π) * ℓ + 0.65)
      = ((m ^ 2 + 2 * (1 - k) * m) - (ℓ ^ 2 + 2 * (1 - k) * ℓ)
        + (u ^ 2 / 4 - 0.597 * π * u + 0.92 * π - m ^ 2 - 2 * (1 - k) * m)) / (2 * π) := by
    field_simp; ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  have hm : u ^ 2 / 4 - 0.597 * π * u + 0.92 * π - m ^ 2 - 2 * (1 - k) * m
      = u * (k + 1.0395 - 1 - 0.597 * π) + (0.92 * π - 1.0395 ^ 2 - 2 * 1.0395 * (k - 1)) := by
    simp only [m]; ring
  have h1 : 0 ≤ u * (k + 1.0395 - 1 - 0.597 * π) := mul_nonneg hu (by linarith)
  nlinarith

private lemma final_arith_low {s u w A r : ℝ} (hs31622 : 31622 ≤ s) (hw2 : w ^ 2 = s) (hw177 : 177 ≤ w)
    (hu64 : u ^ 2 ≤ 64 * w) (hAu : A ≤ u ^ 2 / (8 * π)) (hr : r ≤ 2.8285)
    (hA : A = u ^ 2 / (8 * π) - 0.2985 * u + 1.76) :
    (2 * r * s + 1) / 2 + 3.6 + 0.01 + (s * A + 2.85 * A)
      ≤ s * (u ^ 2 / (8 * π) - 0.2985 * u + 4.64) := by
  have hp := Real.pi_gt_d4
  have h8 : u ^ 2 / (8 * π) ≤ u ^ 2 / 25.13 :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
  have hww : 177 * w ≤ w ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ w by linarith) (show (0 : ℝ) ≤ w - 177 by linarith)]
  have hsmall : 2.85 * A ≤ 0.0411 * s := by
    have : u ^ 2 / 25.13 ≤ 64 * w / 25.13 := by gcongr
    have hws : 64 * w ≤ 0.3616 * s := by rw [← hw2]; linarith
    have : 64 * w / 25.13 ≤ 0.3616 * s / 25.13 := by gcongr
    have h11 : 0.3616 * s / 25.13 ≤ 0.01442 * s := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  have hrs : r * s ≤ 2.8285 * s := mul_le_mul_of_nonneg_right hr (by linarith)
  have e1 : s * A = s * (u ^ 2 / (8 * π)) - 0.2985 * (s * u) + 1.76 * s := by rw [hA]; ring
  have e2 : s * (u ^ 2 / (8 * π) - 0.2985 * u + 4.64)
      = s * (u ^ 2 / (8 * π)) - 0.2985 * (s * u) + 4.64 * s := by ring
  rw [e1, e2]; nlinarith

/-- The explicit ψ bound from the smoothed explicit formula and a quadratic zero-sum estimate. -/
theorem psi_explicit_at_least_one_billion_of_inputs
    (l2lo : 0.6931471803 ≤ Real.log 2) (logProductLower : 1.8371 < Real.log (2 * π))
    (logProductUpper : Real.log (2 * π) < 1.8650) {zeroMass : ℝ → ℝ}
    (smoothedPsi : ∀ (x : ℝ) (h : ℕ), 1 ≤ h → (h : ℝ) + 2 ≤ x →
      |ψ x - x| ≤ h / 2 + 3.6 + 1.5 / h + √(x + h) * zeroMass (2 * (x + h) / h))
    (zeroMassNonneg : ∀ T : ℝ, 0 ≤ T → 0 ≤ zeroMass T)
    (zeroMassUpper : ∀ T : ℝ, 100 ≤ T →
      zeroMass T ≤ 2 * (Real.log T ^ 2 / (4 * π) +
        (1 - Real.log (2 * π)) / (2 * π) * Real.log T + 0.65))
    {x : ℝ} (hx : 10 ^ 9 ≤ x) :
    |ψ x - x| ≤ √x * (Real.log x ^ 2 / (8 * π) - 0.2985 * Real.log x + 4.64) := by
  have hpi : 0 < π := Real.pi_pos
  have hp := Real.pi_gt_d4
  have hx0 : 0 < x := by linarith
  set s := √x with hs
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs31622 : 31622 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs0 : 0 < s := by linarith
  set w := √s with hw
  have hw2 : w ^ 2 = s := Real.sq_sqrt hs0.le
  have hw177 : 177 ≤ w := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  set u := Real.log x with hu
  have hus : Real.log s = u / 2 := by
    rw [hu, ← hs2, Real.log_pow]; push_cast; ring
  have hu64 : u ^ 2 ≤ 64 * w :=
    log_sq_le_low (by linarith) (by linarith) (by rw [← hs2, ← hw2]; ring)
  have hu0 : 29 * 0.6931471803 ≤ u := by
    have h1 := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 29 ≤ x by norm_num; linarith)
    rw [Real.log_pow] at h1; push_cast at h1
    linarith
  -- the step `h = ⌈2√8 √x⌉`
  set r := √8 with hr
  have hr2 : r ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hrlo : 2.8284 ≤ r := Real.le_sqrt_of_sq_le (by norm_num)
  have hrhi : r ≤ 2.8285 := by nlinarith
  set h : ℕ := ⌈2 * r * s⌉₊ with hhdef
  have hh1 : 2 * r * s ≤ h := Nat.le_ceil _
  have hh2 : (h : ℝ) < 2 * r * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrs : r * s ≤ 2.8285 * s := mul_le_mul_of_nonneg_right hrhi hs0.le
  have hrs' : 2.8284 * s ≤ r * s := mul_le_mul_of_nonneg_right hrlo hs0.le
  have hss : 31622 * s ≤ s ^ 2 := by nlinarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hh : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by linarith)
  have hB := smoothedPsi x h hh (by linarith)
  set T := 2 * (x + h) / h with hTdef
  have hTeq : T = 2 * x / h + 2 := by rw [hTdef]; field_simp
  have hT1 : T ≤ s / r + 2 := by
    have : 2 * x / h ≤ s / r := by
      rw [div_le_div_iff₀ hh0 hr0, ← hs2]
      have := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ s by linarith)
      nlinarith
    linarith
  have hT2 : s / 3 ≤ T := by
    have : s / 3 ≤ 2 * x / h := by
      rw [le_div_iff₀ hh0, ← hs2]
      have := mul_le_mul_of_nonneg_left hh2.le (show 0 ≤ s by linarith)
      nlinarith
    linarith
  have hTpos : 0 < T := by linarith
  have hT100 : 100 ≤ T := by linarith
  -- `F(T) ≤ 2 Ub(T) ≤ u²/(8π) − 0.24 u + 1.7`
  have hF := zeroMassUpper T hT100
  have hlr : Real.log r = 3 / 2 * Real.log 2 := by
    rw [hr, Real.log_sqrt (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hlT : Real.log T ≤ u / 2 - 1.0395 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < T / (s / r) by positivity)
    rw [Real.log_div hTpos.ne' (by positivity), Real.log_div hs0.ne' hr0.ne', hus, hlr] at h1
    have : T / (s / r) - 1 ≤ 0.00018 := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      have : T - s / r ≤ 2 := by linarith
      have : 11179 ≤ s / r := by rw [le_div_iff₀ hr0]; linarith
      linarith
    linarith
  have hlT1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hq := quad_bound_low logProductLower logProductUpper (u := u) (by linarith) hlT1 hlT
  have hF0 : 0 ≤ zeroMass T := zeroMassNonneg T hTpos.le
  set A := u ^ 2 / (8 * π) - 0.2985 * u + 1.76 with hA
  have hFA : zeroMass T ≤ A := hF.trans hq
  have hA0 : 0 ≤ A := hF0.trans hFA
  have hAu : A ≤ u ^ 2 / (8 * π) := by rw [hA]; linarith
  have hsq : √(x + h) ≤ s + 2.85 := by
    rw [show s + 2.85 = √((s + 2.85) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have e : (s + 2.85) ^ 2 = s ^ 2 + 5.7 * s + 8.1225 := by ring
    have hle : x + h ≤ (s + 2.85) ^ 2 := by rw [e, hs2]; linarith
    exact Real.sqrt_le_sqrt hle
  have hz : √(x + h) * zeroMass T ≤ (s + 2.85) * A :=
    mul_le_mul hsq hFA hF0 (by linarith)
  have hh3 : 1.5 / (h : ℝ) ≤ 0.01 := by rw [div_le_iff₀ hh0]; linarith
  calc |ψ x - x| ≤ h / 2 + 3.6 + 1.5 / h + √(x + h) * zeroMass T := hB
    _ ≤ (2 * r * s + 1) / 2 + 3.6 + 0.01 + (s * A + 2.85 * A) := by
        have : (s + 2.85) * A = s * A + 2.85 * A := by ring
        linarith
    _ ≤ s * (u ^ 2 / (8 * π) - 0.2985 * u + 4.64) := final_arith_low hs31622 hw2 hw177 hu64 hAu hrhi hA

theorem log_two_pi_bounds_pilot : 1.8371 < log (2 * π) ∧ log (2 * π) < 1.8650 := by
  have logPiLower : (1.144 : ℝ) < log π := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    have factor : exp 1.144 = exp 1 * exp 0.144 := by
      rw [← Real.exp_add]
      norm_num
    have smallExp := Real.exp_bound' (x := 0.144) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at smallExp
    rw [factor]
    nlinarith [Real.exp_one_lt_d9, Real.pi_gt_d4, Real.exp_pos 0.144]
  have logPiUpper : log π < 1.1718 := by
    have scaled := Real.log_le_sub_one_of_pos (show 0 < π / 4 by positivity)
    rw [Real.log_div Real.pi_pos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow] at scaled
    push_cast at scaled
    linarith [Real.pi_lt_d4, Real.log_two_lt_d9]
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The same bound with all logarithmic rounding verified over concrete real numbers. -/
theorem psi_explicit_at_least_one_billion_of_zero_estimates {zeroMass : ℝ → ℝ}
    (smoothedPsi : ∀ (x : ℝ) (h : ℕ), 1 ≤ h → (h : ℝ) + 2 ≤ x →
      |ψ x - x| ≤ h / 2 + 3.6 + 1.5 / h + √(x + h) * zeroMass (2 * (x + h) / h))
    (zeroMassNonneg : ∀ T : ℝ, 0 ≤ T → 0 ≤ zeroMass T)
    (zeroMassUpper : ∀ T : ℝ, 100 ≤ T →
      zeroMass T ≤ 2 * (Real.log T ^ 2 / (4 * π) +
        (1 - Real.log (2 * π)) / (2 * π) * Real.log T + 0.65))
    {x : ℝ} (hx : 10 ^ 9 ≤ x) :
    |ψ x - x| ≤ √x * (Real.log x ^ 2 / (8 * π) - 0.2985 * Real.log x + 4.64) :=
  psi_explicit_at_least_one_billion_of_inputs Real.log_two_gt_d9.le log_two_pi_bounds_pilot.1
    log_two_pi_bounds_pilot.2 smoothedPsi zeroMassNonneg zeroMassUpper hx

#print axioms psi_explicit_at_least_one_billion_of_zero_estimates

end Schoenfeld
