import ChenSections.MiddleRevisedCentralFrequencyConductor
import ChenSections.MiddleRevisedCentralSelbergHarmonic

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- Positive integers in the closed prefix which are coprime to 210. -/
def commonFrequencyCoprimePrefix (bound : ℝ) : Finset ℕ :=
  (Icc 1 ⌊bound⌋₊).filter (fun n => n.Coprime 210)

theorem mem_commonFrequencyCoprimePrefix {bound : ℝ} {n : ℕ} :
    n ∈ commonFrequencyCoprimePrefix bound ↔ 0 < n ∧ (n : ℝ) ≤ bound ∧ n.Coprime 210 := by
  constructor
  · intro member
    obtain ⟨interval, coprime⟩ := mem_filter.mp member
    obtain ⟨lower, upper⟩ := mem_Icc.mp interval
    have positive : 0 < n := lower
    exact ⟨positive, (Nat.le_floor_iff' positive.ne').mp upper, coprime⟩
  · rintro ⟨positive, upper, coprime⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨positive, Nat.le_floor upper⟩, coprime⟩

private theorem coprime_indicatorSum_eq_count (bound : ℝ) :
    (∑ n ∈ Icc 1 ⌊bound⌋₊, if n.Coprime 210 then (1 : ℝ) else 0) =
      upperSwitchSelbergCoprimeCount bound := by
  have includeZero : Icc 0 ⌊bound⌋₊ = insert 0 (Icc 1 ⌊bound⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [upperSwitchSelbergCoprimeCount, includeZero, sum_insert (by simp), ite_eq_right (by decide), zero_add]

theorem commonFrequency_coprimePrefix_card_eq (bound : ℝ) :
    ((commonFrequencyCoprimePrefix bound).card : ℝ) = upperSwitchSelbergCoprimeCount bound := by
  unfold commonFrequencyCoprimePrefix
  rw [card_filter, Nat.cast_sum, ← coprime_indicatorSum_eq_count]
  apply sum_congr rfl
  intro n _
  split_ifs <;> norm_num

theorem commonFrequency_coprimePrefix_card_le {bound : ℝ} (boundNonnegative : 0 ≤ bound) :
    ((commonFrequencyCoprimePrefix bound).card : ℝ) ≤ (8 / 35) * bound + 53 / 35 := by
  rw [commonFrequency_coprimePrefix_card_eq]
  linarith only [(abs_le.mp (upperSwitchSelbergCoprimeCount_error boundNonnegative)).2]

theorem commonFrequency_coprimePrefix_card_le_bound {bound : ℝ} (boundNonnegative : 0 ≤ bound) :
    ((commonFrequencyCoprimePrefix bound).card : ℝ) ≤ bound := by
  have count := card_le_card (filter_subset (fun n : ℕ => n.Coprime 210) (Icc 1 ⌊bound⌋₊))
  have countBound : (commonFrequencyCoprimePrefix bound).card ≤ ⌊bound⌋₊ := by
    simpa [commonFrequencyCoprimePrefix, Nat.card_Icc] using count
  exact (Nat.cast_le.mpr countBound).trans (Nat.floor_le boundNonnegative)

theorem commonFrequency_coprimePrefix_sum_reciprocal (bound : ℝ) :
    (∑ n ∈ commonFrequencyCoprimePrefix bound, 1 / (n : ℝ)) =
      upperSwitchSelbergCoprimeHarmonic bound := by
  rw [commonFrequencyCoprimePrefix, sum_filter, upperSwitchSelbergCoprimeHarmonic]
  simp only [upperSwitchSelbergHarmonicCoefficient_apply, one_div]

private theorem sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ j ∈ Icc 1 n, f j) = ∑ k ∈ range n, f (k + 1) := by
  let succEmbed : ℕ ↪ ℕ := ⟨fun k => k + 1, fun _ _ equal => Nat.add_right_cancel equal⟩
  have indices : (range n).map succEmbed = Icc 1 n := by
    ext k
    constructor
    · intro member
      obtain ⟨j, indexed, rfl⟩ := mem_map.mp member
      have below := mem_range.mp indexed
      apply mem_Icc.mpr
      change 1 ≤ j + 1 ∧ j + 1 ≤ n
      omega
    · intro member
      obtain ⟨one, below⟩ := mem_Icc.mp member
      refine mem_map.mpr ⟨k - 1, mem_range.mpr (by omega), ?_⟩
      change k - 1 + 1 = k
      omega
  rw [← indices, sum_map]
  rfl

private theorem upper_prefix_weighted {bound : ℝ} (coefficient weight : ℕ → ℝ)
    (coefficientUpper : ∀ n : ℕ, (∑ k ∈ range n, coefficient k) ≤ bound)
    (weightNonnegative : ∀ k, 0 ≤ weight k) (weightAntitone : Antitone weight) (n : ℕ) :
    (∑ k ∈ range n, coefficient k * weight k) ≤ bound * weight 0 := by
  have estimate (count : ℕ) : (∑ k ∈ range count, coefficient k * weight k) ≤
      bound * (weight 0 - weight count) + (∑ k ∈ range count, coefficient k) * weight count := by
    induction count with
    | zero => simp
    | succ count previous =>
      rw [sum_range_succ (fun k => coefficient k * weight k)]
      have step := mul_nonneg (sub_nonneg.mpr (coefficientUpper (count + 1)))
        (sub_nonneg.mpr (weightAntitone (Nat.le_succ count)))
      calc
        _ ≤ bound * (weight 0 - weight count) + (∑ k ∈ range count, coefficient k) * weight count +
            coefficient count * weight count := add_le_add_left previous _
        _ = bound * (weight 0 - weight count) + (∑ k ∈ range (count + 1), coefficient k) * weight count := by
          rw [sum_range_succ]
          ring
        _ ≤ _ := by nlinarith only [step]
  calc
    _ ≤ bound * (weight 0 - weight n) + (∑ k ∈ range n, coefficient k) * weight n := estimate n
    _ ≤ bound * (weight 0 - weight n) + bound * weight n :=
      add_le_add_right (mul_le_mul_of_nonneg_right (coefficientUpper n) (weightNonnegative n)) _
    _ = _ := by ring

private theorem invSqrt_succ_le (n : ℕ) :
    1 / sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * (sqrt ((n + 1 : ℕ) : ℝ) - sqrt (n : ℝ)) := by
  have positive : 0 < sqrt ((n + 1 : ℕ) : ℝ) := sqrt_pos.mpr (by positivity)
  have ordered : sqrt (n : ℝ) ≤ sqrt ((n + 1 : ℕ) : ℝ) := by
    apply sqrt_le_sqrt
    exact_mod_cast Nat.le_succ n
  have totalPositive : 0 < sqrt ((n + 1 : ℕ) : ℝ) + sqrt (n : ℝ) :=
    add_pos_of_pos_of_nonneg positive (sqrt_nonneg _)
  have difference :
      1 / (sqrt ((n + 1 : ℕ) : ℝ) + sqrt (n : ℝ)) =
        sqrt ((n + 1 : ℕ) : ℝ) - sqrt (n : ℝ) := by
    apply (div_eq_iff totalPositive.ne').mpr
    have squareNew := sq_sqrt (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity)
    have squareOld := sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    push_cast at squareNew ⊢
    nlinarith only [squareNew, squareOld]
  rw [← difference, mul_one_div]
  exact (div_le_div_iff₀ positive totalPositive).mpr (by linarith only [ordered])

private theorem sum_invSqrt_succ_le (n : ℕ) :
    (∑ k ∈ range n, 1 / sqrt ((k + 1 : ℕ) : ℝ)) ≤ 2 * sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n previous =>
    rw [sum_range_succ]
    linarith only [previous, invSqrt_succ_le n]

/-- The weighted prefix inequality with the mod-210 endpoint discrepancy. -/
theorem commonFrequency_coprimePrefix_min_sqrt_le {bound scale : ℝ}
    (boundNonnegative : 0 ≤ bound) (scaleNonnegative : 0 ≤ scale) :
    (∑ v ∈ commonFrequencyCoprimePrefix bound, min bound (scale / sqrt (v : ℝ))) ≤
      2 * (8 / 35) * scale * sqrt bound + (53 / 35) * bound := by
  let indicator (k : ℕ) : ℝ := if (k + 1).Coprime 210 then 1 else 0
  let weight (k : ℕ) := min bound (scale / sqrt ((k + 1 : ℕ) : ℝ))
  have discrepancy (n : ℕ) : (∑ k ∈ range n, (indicator k - (8 / 35 : ℝ))) ≤ 53 / 35 := by
    have prefixCount : (∑ k ∈ range n, indicator k) = upperSwitchSelbergCoprimeCount (n : ℝ) := by
      rw [← coprime_indicatorSum_eq_count, Nat.floor_natCast, sum_Icc_one_eq_range]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, prefixCount]
    have direct := (abs_le.mp (upperSwitchSelbergCoprimeCount_error (Nat.cast_nonneg n))).2
    linarith only [direct]
  have weightNonnegative (k : ℕ) : 0 ≤ weight k :=
    le_min boundNonnegative (div_nonneg scaleNonnegative (sqrt_nonneg _))
  have weightAntitone : Antitone weight := by
    intro k j ordered
    unfold weight
    apply min_le_min_left
    exact div_le_div_of_nonneg_left scaleNonnegative (sqrt_pos.mpr (by positivity))
      (sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ ordered))
  have weighted := upper_prefix_weighted (fun k => indicator k - (8 / 35 : ℝ)) weight discrepancy
    weightNonnegative weightAntitone ⌊bound⌋₊
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at weighted
  have sumWeight : (∑ k ∈ range ⌊bound⌋₊, weight k) ≤ 2 * scale * sqrt bound := by
    calc
      _ ≤ ∑ k ∈ range ⌊bound⌋₊, scale * (1 / sqrt ((k + 1 : ℕ) : ℝ)) := by
        apply sum_le_sum
        intro k _
        dsimp only [weight]
        exact (min_le_right _ _).trans_eq (by rw [mul_one_div])
      _ ≤ scale * (2 * sqrt (⌊bound⌋₊ : ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_invSqrt_succ_le _) scaleNonnegative
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm scale 2]
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le boundNonnegative)) (by positivity)
  have source :
      (∑ v ∈ commonFrequencyCoprimePrefix bound, min bound (scale / sqrt (v : ℝ))) =
        ∑ k ∈ range ⌊bound⌋₊, indicator k * weight k := by
    rw [commonFrequencyCoprimePrefix, sum_filter, sum_Icc_one_eq_range]
    apply sum_congr rfl
    intro k _
    dsimp only [indicator, weight]
    split_ifs <;> simp
  rw [source]
  have first := mul_le_mul_of_nonneg_left sumWeight (by norm_num : (0 : ℝ) ≤ 8 / 35)
  have second := mul_le_mul_of_nonneg_left
    (show weight 0 ≤ bound from min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 53 / 35)
  nlinarith only [weighted, first, second]

#print axioms commonFrequency_coprimePrefix_min_sqrt_le

end

end ChenSections.MiddleRevised
