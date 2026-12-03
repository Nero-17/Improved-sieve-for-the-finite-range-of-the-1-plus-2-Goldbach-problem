import SprintCentralVolumeTicks

namespace UnifiedSievePilot

open Finset

/-- The primes in one interval of the actual frozen prefix. -/
def centralEarlyPairBlock (left right : ℕ) : Finset ℕ :=
  (centralVolumePrimePrefix 4603).toFinset.filter fun p => left < p ∧ p ≤ right

theorem centralEarlyPairBlock_mem {left right p : ℕ} :
    p ∈ centralEarlyPairBlock left right ↔
      p.Prime ∧ 2 < p ∧ left < p ∧ p ≤ right ∧ p ≤ 4603 := by
  rw [centralEarlyPairBlock, Finset.mem_filter, List.mem_toFinset,
    centralVolumePrimePrefix_mem (by decide : 4603 * 4603 ≤ PsiFinite.baseCover)]
  tauto

noncomputable def centralEarlyPairBlockHarmonic (block : Finset ℕ) : ℝ :=
  ∑ p ∈ block, (p : ℝ)⁻¹

noncomputable def centralEarlyPairBlockCube (block : Finset ℕ)
    (lower upper : ℝ) : ℝ :=
  (upper ^ 2 + upper * lower + lower ^ 2) * centralEarlyPairBlockHarmonic block -
    (block.card : ℝ) * lower * upper * (lower + upper)

theorem centralEarlyPairBlock_cube_le {block : Finset ℕ} {lower upper : ℝ}
    (lowerNN : 0 ≤ lower)
    (bounds : ∀ p ∈ block, lower ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ upper) :
    ∑ p ∈ block, ((p : ℝ)⁻¹) ^ 3 ≤ centralEarlyPairBlockCube block lower upper := by
  unfold centralEarlyPairBlockCube centralEarlyPairBlockHarmonic
  rw [Finset.mul_sum, show (block.card : ℝ) * lower * upper * (lower + upper) =
      ∑ _p ∈ block, lower * upper * (lower + upper) by simp; ring,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p member
  obtain ⟨left, right⟩ := bounds p member
  have positive : 0 ≤ (p : ℝ)⁻¹ := lowerNN.trans left
  have upperNN := positive.trans right
  have factored := mul_nonneg (mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right))
    (show 0 ≤ (p : ℝ)⁻¹ + lower + upper by positivity)
  nlinarith only [factored]

/-- Double the sum over strictly ordered pairs, then restore the diagonal. -/
theorem centralEarlyPairBlock_double_triangle (block : Finset ℕ)
    (weight : ℕ → ℕ → ℝ) (symmetric : ∀ p q, weight p q = weight q p) :
    2 * (∑ p ∈ block, ∑ q ∈ block.filter (p < ·), weight p q) =
      (∑ p ∈ block, ∑ q ∈ block, weight p q) - ∑ p ∈ block, weight p p := by
  classical
  have transpose : (∑ p ∈ block, ∑ q ∈ block, if q < p then weight p q else 0) =
      ∑ p ∈ block, ∑ q ∈ block, if p < q then weight p q else 0 := by
    rw [Finset.sum_comm]
    simp_rw [symmetric]
  have split (p : ℕ) (member : p ∈ block) :
      (∑ q ∈ block, weight p q) =
        (∑ q ∈ block, if p < q then weight p q else 0) +
        (∑ q ∈ block, if q < p then weight p q else 0) + weight p p := by
    have pointwise (q : ℕ) : weight p q =
        (if p < q then weight p q else 0) +
        (if q < p then weight p q else 0) +
        (if q = p then weight p p else 0) := by
      rcases lt_trichotomy p q with above | rfl | below
      · simp [above, not_lt_of_ge above.le, above.ne.symm]
      · simp
      · simp [below, not_lt_of_ge below.le, below.ne]
    calc
      _ = ∑ q ∈ block, ((if p < q then weight p q else 0) +
          (if q < p then weight p q else 0) + (if q = p then weight p p else 0)) :=
        Finset.sum_congr rfl (fun q _ => pointwise q)
      _ = _ := by simp [Finset.sum_add_distrib, member]
  have expand := Finset.sum_congr (s₁ := block) (s₂ := block) rfl split
  simp only [Finset.sum_add_distrib, transpose] at expand
  simp_rw [Finset.sum_filter]
  linarith only [expand]

theorem centralEarlyPairBlock_diagonal_count (block : Finset ℕ) :
    (∑ p ∈ block, ∑ _q ∈ block.filter (p < ·), (1 : ℝ)) =
      (block.card : ℝ) * ((block.card : ℝ) - 1) / 2 := by
  have double := centralEarlyPairBlock_double_triangle block (fun _ _ => 1)
    (fun _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at double ⊢
  nlinarith only [double]

theorem centralEarlyPairBlock_diagonal_harmonic {block : Finset ℕ} (nonempty : block.Nonempty) :
    (∑ p ∈ block, ∑ q ∈ block.filter (p < ·), (p : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤
      (1 - 1 / (block.card : ℝ)) * (centralEarlyPairBlockHarmonic block) ^ 2 / 2 := by
  classical
  let mean := centralEarlyPairBlockHarmonic block / (block.card : ℝ)
  have cardPositive : (0 : ℝ) < block.card := by exact_mod_cast nonempty.card_pos
  have meanMass : (block.card : ℝ) * mean = centralEarlyPairBlockHarmonic block := by
    dsimp [mean]
    field_simp
  have squareNN : 0 ≤ ∑ p ∈ block, ((p : ℝ)⁻¹ - mean) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have squareExpand :
      (∑ p ∈ block, ((p : ℝ)⁻¹ - mean) ^ 2) =
        (∑ p ∈ block, ((p : ℝ)⁻¹) ^ 2) -
          (2 * mean) * centralEarlyPairBlockHarmonic block + (block.card : ℝ) * mean ^ 2 := by
    simp_rw [sub_sq, show ∀ x : ℝ, 2 * x * mean = (2 * mean) * x from fun x => by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [centralEarlyPairBlockHarmonic]
  have meanSquare :
      mean * centralEarlyPairBlockHarmonic block =
        (centralEarlyPairBlockHarmonic block) ^ 2 / (block.card : ℝ) := by
    dsimp [mean]
    ring
  have massSquare : (block.card : ℝ) * mean ^ 2 =
      mean * centralEarlyPairBlockHarmonic block := by rw [← meanMass]; ring
  rw [squareExpand, massSquare] at squareNN
  have double := centralEarlyPairBlock_double_triangle block
    (fun p q => (p : ℝ)⁻¹ * (q : ℝ)⁻¹) (fun _ _ => mul_comm _ _)
  have full :
      (∑ p ∈ block, ∑ q ∈ block, (p : ℝ)⁻¹ * (q : ℝ)⁻¹) =
        (centralEarlyPairBlockHarmonic block) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, centralEarlyPairBlockHarmonic, pow_two]
  rw [full] at double
  simp_rw [← pow_two] at double
  rw [← meanSquare] at *
  have rearrange : (1 - 1 / (block.card : ℝ)) * (centralEarlyPairBlockHarmonic block) ^ 2 =
      (centralEarlyPairBlockHarmonic block) ^ 2 -
        mean * centralEarlyPairBlockHarmonic block := by rw [meanSquare]; ring
  rw [rearrange]
  nlinarith only [squareNN, double]

theorem centralEarlyPairBlock_diagonal_cube {block : Finset ℕ}
    (positive : ∀ p ∈ block, 0 < p) :
    (∑ p ∈ block, ∑ q ∈ block.filter (p < ·), ((q : ℝ)⁻¹) ^ 3) ≤
      ((block.card : ℝ) - 1) * (∑ p ∈ block, ((p : ℝ)⁻¹) ^ 3) / 2 := by
  have double := centralEarlyPairBlock_double_triangle block
    (fun p q => ((p : ℝ)⁻¹) ^ 3 + ((q : ℝ)⁻¹) ^ 3) (fun _ _ => add_comm _ _)
  have compare :
      (∑ p ∈ block, ∑ q ∈ block.filter (p < ·), 2 * ((q : ℝ)⁻¹) ^ 3) ≤
        ∑ p ∈ block, ∑ q ∈ block.filter (p < ·), (((p : ℝ)⁻¹) ^ 3 + ((q : ℝ)⁻¹) ^ 3) := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqBlock, ordered⟩ := Finset.mem_filter.mp hq
    have reciprocal : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast positive p hp) (by exact_mod_cast ordered.le)
    have cube := pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℝ)⁻¹) reciprocal 3
    linarith
  have total :
      (∑ p ∈ block, ∑ q ∈ block, (((p : ℝ)⁻¹) ^ 3 + ((q : ℝ)⁻¹) ^ 3)) =
        2 * (block.card : ℝ) * ∑ p ∈ block, ((p : ℝ)⁻¹) ^ 3 := by
    simp_rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have diagonal :
      (∑ p ∈ block, (((p : ℝ)⁻¹) ^ 3 + ((p : ℝ)⁻¹) ^ 3)) =
        2 * ∑ p ∈ block, ((p : ℝ)⁻¹) ^ 3 := by rw [Finset.sum_add_distrib]; ring
  rw [total, diagonal] at double
  simp_rw [← Finset.mul_sum] at compare
  nlinarith only [double, compare]

#print axioms centralEarlyPairBlock_cube_le
#print axioms centralEarlyPairBlock_diagonal_count
#print axioms centralEarlyPairBlock_diagonal_harmonic
#print axioms centralEarlyPairBlock_diagonal_cube

end UnifiedSievePilot
