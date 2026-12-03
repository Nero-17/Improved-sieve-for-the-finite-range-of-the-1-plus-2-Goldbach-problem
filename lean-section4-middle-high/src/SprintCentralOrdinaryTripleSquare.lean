import SprintCentralOrdinaryThetaLower
import SprintCentralTerminalPrimeSquare

namespace UnifiedSievePilot

open Finset MeasureTheory Real Set ChenSections
open private centralTerminal_weightedSquare_abel from SprintCentralTerminalPrimeSquare

noncomputable section

private theorem centralOrdinary_weightedSquare_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (leftLarge : 2000 ≤ left) (ordered : left ≤ right) (logCap : log right ≤ 27) :
    (∑ p ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, log (p : ℝ) / (p : ℝ)^2) ≤
      1.14 / left := by
  have leftPositive : 0 < left := by linarith only [leftLarge]
  have rightPositive := leftPositive.trans_le ordered
  rw [centralTerminal_weightedSquare_abel leftPositive ordered]
  have terminal : Chebyshev.theta right / right^2 ≤ 1.02 / right := by
    have weighted := div_le_div_of_nonneg_right
      (centralOrdinary_theta_bound rightPositive.le) (sq_nonneg right)
    convert weighted using 1
    field_simp [rightPositive.ne']
  have initial : 0.9 / left ≤ Chebyshev.theta left / left^2 := by
    have weighted := div_le_div_of_nonneg_right (centralOrdinary_theta_large_lower leftLarge ((log_le_log leftPositive ordered).trans logCap)) (sq_nonneg left)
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
    have upper := centralOrdinary_theta_bound positive.le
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
    _ ≤ 1.02 / right - 0.9 / left + (2.04 / left - 2.04 / right) :=
      add_le_add (sub_le_sub terminal initial) compared
    _ = 1.14 / left - 1.02 / right := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The actual reciprocal squares in the upper half of an ordered
predecessor pair. The lower endpoint may be the physical split e^w. -/
theorem centralOrdinary_triple_reciprocalSquare [GeneralizedRiemannHypothesis] {left right : ℝ}
    (leftLarge : 2000 ≤ left) (ordered : left ≤ right) (logCap : log right ≤ 27)
    (primes : Finset ℕ) (prime : ∀ p ∈ primes, p.Prime)
    (inside : ∀ p ∈ primes, left < (p : ℝ) ∧ (p : ℝ) ≤ right) :
    (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^2) ≤ 1.14 / (left * log left) := by
  have leftPositive : 0 < left := by linarith only [leftLarge]
  have logPositive : 0 < log left := log_pos (by linarith only [leftLarge])
  have each (p : ℕ) (member : p ∈ primes) :
      (1 : ℝ) / (p : ℝ)^2 ≤ (log (p : ℝ) / (p : ℝ)^2) / log left := by
    have logarithm := log_le_log leftPositive (inside p member).1.le
    apply (le_div_iff₀ logPositive).mpr
    rw [show 1 / (p : ℝ)^2 * log left = log left / (p : ℝ)^2 by ring]
    exact div_le_div_of_nonneg_right logarithm (sq_nonneg _)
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
    _ ≤ ∑ p ∈ primes, (log (p : ℝ) / (p : ℝ)^2) / log left := sum_le_sum each
    _ = (∑ p ∈ primes, log (p : ℝ) / (p : ℝ)^2) / log left := (sum_div _ _ _).symm
    _ ≤ (1.14 / left) / log left := div_le_div_of_nonneg_right
      (expanded.trans (centralOrdinary_weightedSquare_le leftLarge ordered logCap)) logPositive.le
    _ = _ := by rw [div_div]

#print axioms centralOrdinary_triple_reciprocalSquare

end
end UnifiedSievePilot

