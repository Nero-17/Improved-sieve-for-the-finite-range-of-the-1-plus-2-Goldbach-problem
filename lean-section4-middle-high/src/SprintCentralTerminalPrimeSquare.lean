import SprintCentralTerminalTheta
import Mathlib.NumberTheory.AbelSummation

namespace UnifiedSievePilot

open Finset MeasureTheory Real Set ChenSections

noncomputable section

private theorem centralTerminal_reciprocalSquare_derivative {x : ℝ} (positive : 0 < x) :
    HasDerivAt (fun x : ℝ => 1 / x^2) (-(2 / x^3)) x := by
  convert (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).pow 2)
    (pow_ne_zero _ positive.ne') using 1
  simp only [Pi.pow_apply, id_eq, zero_mul, zero_sub, one_mul]
  field_simp [positive.ne'] <;> ring

set_option maxHeartbeats 700000 in
private theorem centralTerminal_weightedSquare_abel {left right : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    (∑ p ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, log (p : ℝ) / (p : ℝ)^2) =
      Chebyshev.theta right / right^2 - Chebyshev.theta left / left^2 +
        ∫ x in left..right, (2 / x^3) * Chebyshev.theta x := by
  let coefficient (p : ℕ) : ℝ := if p.Prime then log (p : ℝ) else 0
  let weight (x : ℝ) := 1 / x^2
  let slope (x : ℝ) := 2 / x^3
  have derivative (x : ℝ) (inside : x ∈ Icc left right) : HasDerivAt weight (-slope x) x :=
    centralTerminal_reciprocalSquare_derivative (leftPositive.trans_le inside.1)
  have slopeContinuous : ContinuousOn slope (Icc left right) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x inside => by
        change x ^ 3 ≠ 0
        exact pow_ne_zero 3 (leftPositive.trans_le inside.1).ne')
  have derivativeIntegrable : IntegrableOn (deriv weight) (Icc left right) := by
    apply ContinuousOn.integrableOn_Icc
    exact slopeContinuous.neg.congr (fun x inside => (derivative x inside).deriv)
  have thetaPrefix (x : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, coefficient p) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc]
    unfold coefficient
    rw [← sum_filter]
  have abel := sum_mul_eq_sub_sub_integral_mul coefficient (f := weight)
    leftPositive.le ordered (fun x inside => (derivative x inside).differentiableAt) derivativeIntegrable
  simp only [thetaPrefix] at abel
  have integralReplace : (∫ x in Ioc left right, deriv weight x * Chebyshev.theta x) =
      ∫ x in Ioc left right, (-slope x) * Chebyshev.theta x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x inside
    change deriv weight x * Chebyshev.theta x = (-slope x) * Chebyshev.theta x
    rw [(derivative x ⟨inside.1.le, inside.2⟩).deriv]
  calc
    _ = ∑ p ∈ Finset.Ioc ⌊left⌋₊ ⌊right⌋₊, weight p * coefficient p := by
      rw [sum_filter]
      exact sum_congr rfl fun p _ => by
        by_cases prime : p.Prime <;> simp [prime, coefficient, weight, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [abel, integralReplace, intervalIntegral.integral_of_le ordered]
      simp only [neg_mul, integral_neg, sub_neg_eq_add, weight]
      ring

private theorem centralTerminal_weightedSquare_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (leftLarge : 4500 ≤ left) (ordered : left ≤ right) :
    (∑ p ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, log (p : ℝ) / (p : ℝ)^2) ≤
      1.24 / left := by
  have leftPositive : 0 < left := by linarith only [leftLarge]
  have rightPositive := leftPositive.trans_le ordered
  rw [centralTerminal_weightedSquare_abel leftPositive ordered]
  have terminal : Chebyshev.theta right / right^2 ≤ 1.02 / right := by
    have weighted := div_le_div_of_nonneg_right
      (sprintCentralTerminal_theta_bounds (leftLarge.trans ordered)).2 (sq_nonneg right)
    convert weighted using 1
    field_simp [rightPositive.ne']
  have initial : 0.8 / left ≤ Chebyshev.theta left / left^2 := by
    have weighted := div_le_div_of_nonneg_right (sprintCentralTerminal_theta_bounds leftLarge).1 (sq_nonneg left)
    convert weighted using 1
    field_simp [leftPositive.ne']
  have slopeContinuous : ContinuousOn (fun x : ℝ => 2 / x^3) (Icc left right) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x inside => by
        change x ^ 3 ≠ 0
        exact pow_ne_zero 3 (leftPositive.trans_le inside.1).ne')
  have upperContinuous : ContinuousOn (fun x : ℝ => 2.04 / x^2) (Icc left right) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x inside => by
        change x ^ 2 ≠ 0
        exact pow_ne_zero 2 (leftPositive.trans_le inside.1).ne')
  have thetaIntegrable := Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := left) (b := right)
  have actualIntegrable : IntervalIntegrable (fun x => (2 / x^3) * Chebyshev.theta x) volume left right :=
    thetaIntegrable.continuousOn_mul (uIcc_of_le ordered ▸ slopeContinuous)
  have capIntegrable := upperContinuous.intervalIntegrable_of_Icc ordered (μ := volume)
  have compared := intervalIntegral.integral_mono_on ordered actualIntegrable capIntegrable (fun x inside => by
    have positive := leftPositive.trans_le inside.1
    have upper := (sprintCentralTerminal_theta_bounds (leftLarge.trans inside.1)).2
    calc
      _ ≤ (2 / x^3) * (1.02 * x) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by field_simp [positive.ne']; ring)
  have densityIntegral : (∫ x in left..right, (2.04 : ℝ) / x^2) = 2.04 / left - 2.04 / right := by
    have derivative (x : ℝ) (inside : x ∈ uIcc left right) :
        HasDerivAt (fun y : ℝ => -(2.04 / y)) (2.04 / x^2) x := by
      rw [uIcc_of_le ordered] at inside
      have positive := leftPositive.trans_le inside.1
      convert ((hasDerivAt_const x (2.04 : ℝ)).div (hasDerivAt_id' x) positive.ne').neg using 1
      simp [neg_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative capIntegrable]
    ring
  rw [densityIntegral] at compared
  calc
    _ ≤ 1.02 / right - 0.8 / left + (2.04 / left - 2.04 / right) :=
      add_le_add (sub_le_sub terminal initial) compared
    _ = 1.24 / left - 1.02 / right := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The actual reciprocal costs of the prime squares. The finite set can
omit arbitrary primes from the physical interval. -/
theorem sprintCentralTerminal_primeSquare_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (leftLarge : 4500 ≤ left) (ordered : left ≤ right)
    (primes : Finset ℕ) (prime : ∀ p ∈ primes, p.Prime)
    (inside : ∀ p ∈ primes, left < (p : ℝ) ∧ (p : ℝ) ≤ right) :
    (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1.25 / (left * log left) := by
  have leftPositive : 0 < left := by linarith only [leftLarge]
  have logPositive : 0 < log left := log_pos (by linarith only [leftLarge])
  have each (p : ℕ) (member : p ∈ primes) :
      (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (1.001 / log left) * (log (p : ℝ) / (p : ℝ)^2) := by
    have pLarge := leftLarge.trans_lt (inside p member).1
    have positive : (0 : ℝ) < p := by linarith only [pLarge]
    have minusPositive : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [pLarge]
    have logBound := log_le_log leftPositive (inside p member).1.le
    calc
      _ ≤ 1.001 / (p : ℝ)^2 := (div_le_div_iff₀ (mul_pos positive minusPositive) (sq_pos_of_pos positive)).mpr (by
        have coefficient : (p : ℝ) ≤ 1.001 * ((p : ℝ) - 1) := by linarith only [pLarge]
        nlinarith only [mul_le_mul_of_nonneg_left coefficient positive.le])
      _ = (1.001 / log left) * (log left / (p : ℝ)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right logBound (sq_nonneg _)) (by positivity)
  have subset : primes ⊆ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime := by
    intro p member
    exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt leftPositive.le).mpr (inside p member).1,
        (Nat.le_floor_iff (leftPositive.trans_le ordered).le).mpr (inside p member).2⟩, prime p member⟩
  have expanded : (∑ p ∈ primes, log (p : ℝ) / (p : ℝ)^2) ≤
      ∑ p ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, log (p : ℝ) / (p : ℝ)^2 := by
    apply sum_le_sum_of_subset_of_nonneg subset
    intro p member _
    exact div_nonneg (log_nonneg (by exact_mod_cast (mem_filter.mp member).2.one_le)) (sq_nonneg _)
  calc
    _ ≤ ∑ p ∈ primes, (1.001 / log left) * (log (p : ℝ) / (p : ℝ)^2) := sum_le_sum each
    _ = (1.001 / log left) * (∑ p ∈ primes, log (p : ℝ) / (p : ℝ)^2) := by rw [mul_sum]
    _ ≤ (1.001 / log left) * (1.24 / left) :=
      mul_le_mul_of_nonneg_left (expanded.trans (centralTerminal_weightedSquare_le leftLarge ordered)) (by positivity)
    _ ≤ _ := by
      rw [show (1.001 / log left) * (1.24 / left) = 1.24124 / (left * log left) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms sprintCentralTerminal_primeSquare_le

end

end UnifiedSievePilot
