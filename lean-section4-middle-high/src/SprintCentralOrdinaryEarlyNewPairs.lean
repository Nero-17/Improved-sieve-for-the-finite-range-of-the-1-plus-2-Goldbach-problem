import SprintCentralOrdinaryEarlyPairSum
import SprintCentralOrdinaryEarlyFrozenMass
import SprintCentralOrdinaryEarlyNewMass

namespace UnifiedSievePilot

open Real Finset
open private centralEarly_map_sum_le from SprintCentralOrdinaryEarlyPairSum

attribute [local irreducible] centralEarlyPairBlock centralEarlyPairIntervals

noncomputable section

private theorem centralEarlyCrossBlock_le {last : ℕ} (cell : ℕ × ℕ) :
    (∑ p ∈ centralEarlyPairBlock cell.1 cell.2,
      min (exp (centralLastPrimeMaxCharge last : ℝ) / 4603^2) ((p : ℝ)⁻¹)) ≤
      centralEarlyFrozenCrossBlock last cell := by
  unfold centralEarlyFrozenCrossBlock
  apply le_min
  · calc
      _ ≤ ∑ _p ∈ centralEarlyPairBlock cell.1 cell.2,
          exp (centralLastPrimeMaxCharge last : ℝ) / 4603^2 :=
        sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · exact sum_le_sum fun _ _ => min_le_right _ _

theorem centralEarlyMixedPairSum_le {last : ℕ} (lastLarge : 2 ≤ last)
    (old new : Finset ℕ) (support : ∀ p ∈ old, p.Prime ∧ last < p ∧ p ≤ 4603)
    (price : ℕ × ℕ → ℝ) {threshold mass : ℝ} (thresholdPos : 0 < threshold)
    (harmonic : centralEarlyPairBlockHarmonic new ≤ mass)
    (pointwise : ∀ p ∈ old, ∀ s ∈ new,
      price (p, s) ≤ min (exp (centralLastPrimeMaxCharge last : ℝ) / 4603^2)
        ((p : ℝ)⁻¹) * (s : ℝ)⁻¹ / threshold) :
    (∑ p ∈ old, ∑ s ∈ new, price (p, s)) ≤
      ((centralEarlyPairIntervals last).map (centralEarlyFrozenCrossBlock last)).sum * mass / threshold := by
  let cap : ℕ → ℝ := fun p => min (exp (centralLastPrimeMaxCharge last : ℝ) / 4603^2) ((p : ℝ)⁻¹)
  have nonnegative (p : ℕ) : 0 ≤ cap p := le_min (by positivity) (by positivity)
  have supportCover :
      ∀ p ∈ old, ∃ cell ∈ centralEarlyPairIntervals last, p ∈ centralEarlyPairBlock cell.1 cell.2 := by
    intro p member
    obtain ⟨prime, larger, finite⟩ := support p member
    exact centralEarlyPairBlock_cover prime (lastLarge.trans_lt larger) larger finite
  let block (cell : ℕ × ℕ) := centralEarlyPairBlock cell.1 cell.2
  have bounded : (∑ p ∈ old, cap p) ≤
      ((centralEarlyPairIntervals last).map fun cell => ∑ p ∈ block cell, cap p).sum :=
    @centralEarly_nonnegative_sum_cover (ℕ × ℕ) ℕ _ (centralEarlyPairIntervals last)
      block cap nonnegative old supportCover
  have mapped :
      ((centralEarlyPairIntervals last).map fun cell => ∑ p ∈ block cell, cap p).sum ≤
        ((centralEarlyPairIntervals last).map (centralEarlyFrozenCrossBlock last)).sum :=
    @centralEarly_map_sum_le (ℕ × ℕ) (fun cell => ∑ p ∈ block cell, cap p)
      (centralEarlyFrozenCrossBlock last) (centralEarlyPairIntervals last)
      (fun cell _ => centralEarlyCrossBlock_le (last := last) cell)
  have oldBound : (∑ p ∈ old, cap p) ≤
      ((centralEarlyPairIntervals last).map (centralEarlyFrozenCrossBlock last)).sum := bounded.trans mapped
  have harmonicNN : 0 ≤ centralEarlyPairBlockHarmonic new := by
    unfold centralEarlyPairBlockHarmonic
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ p ∈ old, ∑ s ∈ new, cap p * (s : ℝ)⁻¹ / threshold :=
      sum_le_sum fun p hp => sum_le_sum fun s hs => pointwise p hp s hs
    _ = (∑ p ∈ old, cap p) * centralEarlyPairBlockHarmonic new / threshold := by
      unfold centralEarlyPairBlockHarmonic
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul oldBound harmonic harmonicNN
        ((sum_nonneg fun p (_ : p ∈ old) => nonnegative p).trans oldBound)) thresholdPos.le

theorem centralEarlyNewPairSum_le (new : Finset ℕ) (price : ℕ × ℕ → ℝ)
    {charge threshold mass : ℝ} (thresholdPos : 0 < threshold) (chargeNN : 0 ≤ charge)
    (harmonic : centralEarlyPairBlockHarmonic new ≤ mass)
    (pointwise : ∀ p ∈ new, ∀ s ∈ new, p < s →
      price (p, s) ≤ charge * ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / threshold) :
    (∑ p ∈ new, ∑ s ∈ new.filter (p < ·), price (p, s)) ≤
      charge * mass^2 / (2 * threshold) := by
  have harmonicNN : 0 ≤ centralEarlyPairBlockHarmonic new := by
    unfold centralEarlyPairBlockHarmonic
    exact sum_nonneg fun _ _ => by positivity
  have double := centralEarlyPairBlock_double_triangle new (fun p s => (p : ℝ)⁻¹ * (s : ℝ)⁻¹)
    (fun p s => mul_comm _ _)
  have square :
      (∑ p ∈ new, ∑ s ∈ new, (p : ℝ)⁻¹ * (s : ℝ)⁻¹) =
        centralEarlyPairBlockHarmonic new ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, centralEarlyPairBlockHarmonic, pow_two]
  rw [square] at double
  have diagonalNN : 0 ≤ ∑ p ∈ new, (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
    sum_nonneg fun _ _ => by positivity
  have harmonicPair :
      (∑ p ∈ new, ∑ s ∈ new.filter (p < ·), (p : ℝ)⁻¹ * (s : ℝ)⁻¹) ≤ mass^2 / 2 := by
    have cap := pow_le_pow_left₀ harmonicNN harmonic 2
    linarith only [double, diagonalNN, cap]
  calc
    _ ≤ ∑ p ∈ new, ∑ s ∈ new.filter (p < ·), charge * ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / threshold :=
      sum_le_sum fun p hp => sum_le_sum fun s hs =>
        pointwise p hp s (mem_filter.mp hs).1 (mem_filter.mp hs).2
    _ = charge * (∑ p ∈ new, ∑ s ∈ new.filter (p < ·), (p : ℝ)⁻¹ * (s : ℝ)⁻¹) / threshold := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ charge * (mass^2 / 2) / threshold :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left harmonicPair chargeNN) thresholdPos.le
    _ = _ := by ring

#print axioms centralEarlyMixedPairSum_le
#print axioms centralEarlyNewPairSum_le

end
end UnifiedSievePilot
