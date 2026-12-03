import Mathlib

namespace UnifiedSievePilot

noncomputable section

open scoped BigOperators

/-- The mark sum and conductor moment on any fixed finite squarefree support.
The same identity holds for the all-prime and projected supports. -/
theorem sprintChord_weightedMoment_eq {support : Finset ℕ} (factor weight : ℕ → ℝ)
    (reciprocalRadius : ℝ) :
    reciprocalRadius * (∑ m ∈ support, (1 - factor m * reciprocalRadius) * weight m) =
      (∑ m ∈ support, weight m) * reciprocalRadius -
        (∑ m ∈ support, factor m * weight m) * reciprocalRadius ^ 2 := by
  classical
  calc
    _ = ∑ m ∈ support,
        (weight m * reciprocalRadius - factor m * weight m * reciprocalRadius ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]

/-- Nonnegative quadratic coefficients give a lower secant enclosure for
both fixed-support moments, with no derivative or case split at the vertex. -/
theorem sprintChord_moment_secant_lower {linear quadratic left right reciprocalRadius : ℝ}
    (quadraticNonnegative : 0 ≤ quadratic) (ordered : left < right)
    (leftBound : left ≤ reciprocalRadius) (rightBound : reciprocalRadius ≤ right) :
    ((right - reciprocalRadius) * (linear * left - quadratic * left ^ 2) +
      (reciprocalRadius - left) * (linear * right - quadratic * right ^ 2)) /
      (right - left) ≤ linear * reciprocalRadius - quadratic * reciprocalRadius ^ 2 := by
  apply (div_le_iff₀ (sub_pos.mpr ordered)).2
  have gap := mul_nonneg (mul_nonneg quadraticNonnegative (sub_nonneg.mpr leftBound))
    (sub_nonneg.mpr rightBound)
  calc
    _ ≤ (right - reciprocalRadius) * (linear * left - quadratic * left ^ 2) +
          (reciprocalRadius - left) * (linear * right - quadratic * right ^ 2) +
          quadratic * (reciprocalRadius - left) * (right - reciprocalRadius) * (right - left) := by
        exact le_add_of_nonneg_right (mul_nonneg gap (sub_nonneg.mpr ordered.le))
    _ = _ := by ring

/-- On each finite support interval the lower moment bound comes from the
smaller endpoint value. -/
theorem sprintChord_moment_min_endpoints {linear quadratic left right reciprocalRadius : ℝ}
    (quadraticNonnegative : 0 ≤ quadratic) (ordered : left < right)
    (leftBound : left ≤ reciprocalRadius) (rightBound : reciprocalRadius ≤ right) :
    min (linear * left - quadratic * left ^ 2) (linear * right - quadratic * right ^ 2) ≤
      linear * reciprocalRadius - quadratic * reciprocalRadius ^ 2 := by
  refine le_trans ?_ (sprintChord_moment_secant_lower quadraticNonnegative ordered leftBound rightBound)
  apply (le_div_iff₀ (sub_pos.mpr ordered)).2
  have first := mul_le_mul_of_nonneg_left
    (min_le_left (linear * left - quadratic * left ^ 2) (linear * right - quadratic * right ^ 2))
    (sub_nonneg.mpr rightBound)
  have second := mul_le_mul_of_nonneg_left
    (min_le_right (linear * left - quadratic * left ^ 2) (linear * right - quadratic * right ^ 2))
    (sub_nonneg.mpr leftBound)
  calc
    _ = (right - reciprocalRadius) *
          min (linear * left - quadratic * left ^ 2) (linear * right - quadratic * right ^ 2) +
        (reciprocalRadius - left) *
          min (linear * left - quadratic * left ^ 2) (linear * right - quadratic * right ^ 2) := by ring
    _ ≤ _ := add_le_add first second

/-- If the vertex might occur in the box, the completed-square upper price
works across the entire support interval. -/
theorem sprintChord_moment_vertex_upper {linear quadratic reciprocalRadius : ℝ}
    (quadraticPositive : 0 < quadratic) :
    linear * reciprocalRadius - quadratic * reciprocalRadius ^ 2 ≤ linear ^ 2 / (4 * quadratic) := by
  apply (le_div_iff₀ (by positivity : 0 < 4 * quadratic)).2
  nlinarith [sq_nonneg (2 * quadratic * reciprocalRadius - linear)]

/-- If the conductor charge consumes at most a prescribed share of the
Selberg diagonal deduction, the remaining deduction may be retained in the
upper price before summing over the marking prime. -/
theorem sprintChord_keep_diagonal {normalizer normalizedMoment absorption charge retained : ℝ}
    (normalizerPositive : 0 < normalizer) (momentNonnegative : 0 ≤ normalizedMoment)
    (chargeBound : charge ≤ absorption * (normalizedMoment / normalizer ^ 2))
    (retainedBound : retained ≤ 1 - absorption) :
    (normalizer - normalizedMoment) / normalizer ^ 2 + charge ≤
      1 / normalizer - retained * (normalizedMoment / normalizer ^ 2) := by
  have retainedCharge := mul_le_mul_of_nonneg_right retainedBound
    (div_nonneg momentNonnegative (sq_nonneg normalizer))
  have normalizerIdentity : normalizer / normalizer ^ 2 = 1 / normalizer := by
    field_simp [normalizerPositive.ne']
  rw [sub_div, normalizerIdentity]
  linarith only [chargeBound, retainedCharge, show (1 - absorption) *
    (normalizedMoment / normalizer ^ 2) = normalizedMoment / normalizer ^ 2 -
      absorption * (normalizedMoment / normalizer ^ 2) by ring]

/-- The exact Selberg principal numerator for a squarefree support written
as the normalizer minus the diagonal deduction. -/
theorem sprintChord_diagonal_eq (support : Finset ℕ) (factor : ℕ → ℝ)
    (reciprocalRadius : ℝ) (nonzero : ∀ m ∈ support, factor m ≠ 0) :
    (∑ m ∈ support, factor m * (1 / factor m - reciprocalRadius) ^ 2) =
      (∑ m ∈ support, (1 / factor m - reciprocalRadius)) -
        reciprocalRadius * ∑ m ∈ support, (1 - factor m * reciprocalRadius) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m member
  field_simp [nonzero m member]

private theorem sprintChord_sum_product (support : Finset ℕ) (left right : ℕ → ℝ) :
    (∑ m ∈ support, ∑ n ∈ support, left m * right n) =
      (∑ m ∈ support, left m) * (∑ n ∈ support, right n) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]

/-- Any nonnegative squarefree coefficient list may use a single mass and
a single log moment to price the complete pairwise conductor bound. -/
theorem sprintChord_pairConductor_le (support : Finset ℕ) (coefficient factor : ℕ → ℝ)
    (charge : ℕ → ℕ → ℝ) (base logRate : ℝ)
    (coefficientNonnegative : ∀ m ∈ support, 0 ≤ coefficient m)
    (pairBound : ∀ m ∈ support, ∀ n ∈ support,
      charge m n ≤ factor m * factor n * (base + logRate * (Real.log m + Real.log n))) :
    let mass := fun m => coefficient m * factor m
    (∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n * charge m n) ≤
      base * (∑ m ∈ support, mass m) ^ 2 +
        2 * logRate * (∑ m ∈ support, mass m) * (∑ m ∈ support, mass m * Real.log m) := by
  dsimp only
  let mass := fun m => coefficient m * factor m
  have pair (m n : ℕ) : coefficient m * coefficient n *
      (factor m * factor n * (base + logRate * (Real.log m + Real.log n))) =
        (base * mass m) * mass n + (logRate * (mass m * Real.log m)) * mass n +
          (logRate * mass m) * (mass n * Real.log n) := by
    dsimp only [mass]
    ring
  calc
    _ ≤ ∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n *
        (factor m * factor n * (base + logRate * (Real.log m + Real.log n))) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (pairBound m hm n hn)
        (mul_nonneg (coefficientNonnegative m hm) (coefficientNonnegative n hn))
    _ = _ := by
      simp_rw [pair, Finset.sum_add_distrib, sprintChord_sum_product, ← Finset.mul_sum]
      ring

#print axioms sprintChord_weightedMoment_eq
#print axioms sprintChord_moment_min_endpoints
#print axioms sprintChord_moment_vertex_upper
#print axioms sprintChord_keep_diagonal
#print axioms sprintChord_diagonal_eq
#print axioms sprintChord_pairConductor_le

end

end UnifiedSievePilot
