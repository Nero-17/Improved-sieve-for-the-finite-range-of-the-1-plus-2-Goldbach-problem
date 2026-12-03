import SprintCentralOrdinaryEarlyPairBlocks

namespace UnifiedSievePilot

open Finset

noncomputable section

def centralEarlyPairCuts : List ℕ :=
  [31, 59, 109, 179, 257, 383, 631, 941, 1429, 2213, 3301, 4603]

def centralEarlyPairIntervals (lastPrime : ℕ) : List (ℕ × ℕ) :=
  let cuts := centralEarlyPairCuts.filter (lastPrime < ·)
  (lastPrime :: cuts).zip cuts

/-- Rectangle bound obtained from three independently valid pointwise majorants. -/
theorem centralEarlyPair_rectangle_le {first second : Finset ℕ}
    {price : ℕ → ℕ → ℝ} {boxRate cubeRate harmonicRate lower upper : ℝ}
    (cubeRateNN : 0 ≤ cubeRate) (lowerNN : 0 ≤ lower)
    (reciprocalBounds : ∀ q ∈ second, lower ≤ (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ ≤ upper)
    (boxBound : ∀ p ∈ first, ∀ q ∈ second, price p q ≤ boxRate)
    (cubeBound : ∀ p ∈ first, ∀ q ∈ second, price p q ≤ cubeRate * ((q : ℝ)⁻¹) ^ 3)
    (harmonicBound : ∀ p ∈ first, ∀ q ∈ second,
      price p q ≤ harmonicRate * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹)) :
    (∑ p ∈ first, ∑ q ∈ second, price p q) ≤
      min (min (boxRate * (first.card : ℝ) * (second.card : ℝ))
        (cubeRate * (first.card : ℝ) * centralEarlyPairBlockCube second lower upper))
        (harmonicRate * centralEarlyPairBlockHarmonic first * centralEarlyPairBlockHarmonic second) := by
  apply le_min (le_min ?_ ?_) ?_
  · calc
      _ ≤ ∑ p ∈ first, ∑ q ∈ second, boxRate :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => boxBound p hp q hq
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · calc
      _ ≤ ∑ p ∈ first, ∑ q ∈ second, cubeRate * ((q : ℝ)⁻¹) ^ 3 :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => cubeBound p hp q hq
      _ = (cubeRate * (first.card : ℝ)) * ∑ q ∈ second, ((q : ℝ)⁻¹) ^ 3 := by
        simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (centralEarlyPairBlock_cube_le lowerNN reciprocalBounds)
        (mul_nonneg cubeRateNN (Nat.cast_nonneg _))
  · calc
      _ ≤ ∑ p ∈ first, ∑ q ∈ second, harmonicRate * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => harmonicBound p hp q hq
      _ = _ := by
        simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        unfold centralEarlyPairBlockHarmonic
        rw [← Finset.mul_sum]

/-- The ordered-pair bound inside a single nonempty prime block. -/
theorem centralEarlyPair_diagonal_le {block : Finset ℕ}
    {price : ℕ → ℕ → ℝ} {boxRate cubeRate harmonicRate lower upper : ℝ}
    (nonempty : block.Nonempty) (positive : ∀ p ∈ block, 0 < p)
    (boxRateNN : 0 ≤ boxRate) (cubeRateNN : 0 ≤ cubeRate) (harmonicRateNN : 0 ≤ harmonicRate)
    (lowerNN : 0 ≤ lower)
    (reciprocalBounds : ∀ q ∈ block, lower ≤ (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ ≤ upper)
    (boxBound : ∀ p ∈ block, ∀ q ∈ block, p < q → price p q ≤ boxRate)
    (cubeBound : ∀ p ∈ block, ∀ q ∈ block, p < q → price p q ≤ cubeRate * ((q : ℝ)⁻¹) ^ 3)
    (harmonicBound : ∀ p ∈ block, ∀ q ∈ block, p < q →
      price p q ≤ harmonicRate * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹)) :
    (∑ p ∈ block, ∑ q ∈ block.filter (p < ·), price p q) ≤
      min (min (boxRate * ((block.card : ℝ) * ((block.card : ℝ) - 1) / 2))
        (cubeRate * (((block.card : ℝ) - 1) * centralEarlyPairBlockCube block lower upper / 2)))
        (harmonicRate * ((1 - 1 / (block.card : ℝ)) * (centralEarlyPairBlockHarmonic block) ^ 2 / 2)) := by
  have countNN : 0 ≤ (block.card : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.succ_le_of_lt nonempty.card_pos))
  apply le_min (le_min ?_ ?_) ?_
  · calc
      _ ≤ ∑ p ∈ block, ∑ q ∈ block.filter (p < ·), boxRate * (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨member, ordered⟩
        simpa using boxBound p hp q member ordered
      _ ≤ _ := by
        simp_rw [← Finset.mul_sum]
        rw [centralEarlyPairBlock_diagonal_count]
  · calc
      _ ≤ ∑ p ∈ block, ∑ q ∈ block.filter (p < ·), cubeRate * ((q : ℝ)⁻¹) ^ 3 :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
          cubeBound p hp q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      _ ≤ _ := by
        simp_rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left ?_ cubeRateNN
        exact (centralEarlyPairBlock_diagonal_cube positive).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (centralEarlyPairBlock_cube_le lowerNN reciprocalBounds) countNN) (by norm_num))
  · calc
      _ ≤ ∑ p ∈ block, ∑ q ∈ block.filter (p < ·), harmonicRate * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
          harmonicBound p hp q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      _ ≤ _ := by
        have pulled :
            (∑ p ∈ block, ∑ q ∈ block.filter (p < ·), harmonicRate * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹)) =
              harmonicRate * ∑ p ∈ block, ∑ q ∈ block.filter (p < ·), (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
          simp_rw [← Finset.mul_sum]
        rw [pulled]
        exact mul_le_mul_of_nonneg_left (centralEarlyPairBlock_diagonal_harmonic nonempty) harmonicRateNN

#print axioms centralEarlyPair_rectangle_le
#print axioms centralEarlyPair_diagonal_le

end
end UnifiedSievePilot
