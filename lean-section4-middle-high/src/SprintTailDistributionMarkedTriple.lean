import SprintTailDistributionMarkedFive
import SprintTailDistributionInverseSquare

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

private theorem tail_prime_finset_card_le (support : Finset ℕ) {cap : ℝ}
    (capNonneg : 0 ≤ cap) (included : ∀ q ∈ support, q.Prime ∧ (q : ℝ) ≤ cap) :
    (support.card : ℝ) ≤ tailDistributionPrimeCount cap := by
  unfold tailDistributionPrimeCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q present
  obtain ⟨prime, below⟩ := included q present
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff capNonneg).mpr below⟩, prime⟩

/-- Possible ordered marked triples after retaining the first tested cubic
constraint on the larger of the two sieving predecessors. -/
noncomputable def tailMarkedTriples (predecessors marks : Finset ℕ) (height : ℝ) :
    Finset (Σ _ : ℕ, ℕ × ℕ) :=
  predecessors.sigma fun larger => (predecessors.filter fun smaller => smaller ≤ larger) ×ˢ
    (marks.filter fun mark : ℕ => (mark : ℝ) * (larger : ℝ)^3 ≤ height)

/-- A rectangular count below the switch and an integer reciprocal-square
tail above it, retaining the exterior prime count in both pieces. -/
theorem tail_marked_triples_card_le [GeneralizedRiemannHypothesis]
    (predecessors marks : Finset ℕ) {height switch exteriorCutoff markCap : ℝ}
    (heightNonneg : 0 ≤ height) (switchLarge : 2 ≤ switch)
    (outsideLarge : 14938 ≤ exteriorCutoff) (outsideLog : 105 / 4 ≤ log exteriorCutoff)
    (markCapLarge : 14938 ≤ markCap) (markCapLog : 105 / 4 ≤ log markCap)
    (positive : ∀ p ∈ predecessors, 0 < p)
    (markSupport : ∀ q ∈ marks, q.Prime ∧ exteriorCutoff < (q : ℝ) ∧ (q : ℝ) ≤ markCap) :
    ((tailMarkedTriples predecessors marks height).card : ℝ) ≤
      switch^2 * (1.058 * markCap / log markCap) +
        (1.058 * height / log exteriorCutoff) * (2 / switch) := by
  let small := predecessors.filter (fun p : ℕ => (p : ℝ) ≤ switch)
  let large := predecessors.filter (fun p : ℕ => ¬(p : ℝ) ≤ switch)
  let smaller := fun p : ℕ => predecessors.filter (fun q => q ≤ p)
  let possible := fun p : ℕ => marks.filter (fun q : ℕ => (q : ℝ) * (p : ℝ)^3 ≤ height)
  let fiber := fun p => ((smaller p).card : ℝ) * ((possible p).card : ℝ)
  have outsidePositive : 0 < exteriorCutoff := by linarith only [outsideLarge]
  have logPositive : 0 < log exteriorCutoff := by linarith only [outsideLog]
  have markCapPositive : 0 < markCap := by linarith only [markCapLarge]
  have markLogPositive : 0 < log markCap := by linarith only [markCapLog]
  have countSmaller (p : ℕ) : ((smaller p).card : ℝ) ≤ p := by
    have contained : smaller p ⊆ Icc 1 p := by
      intro q member
      exact mem_Icc.mpr ⟨positive q (mem_filter.mp member).1, (mem_filter.mp member).2⟩
    have natural := card_le_card contained
    rw [Nat.card_Icc] at natural
    norm_num at natural
    exact_mod_cast natural
  have smallCard : (small.card : ℝ) ≤ switch := by
    have contained : small ⊆ Icc 1 ⌊switch⌋₊ := by
      intro p member
      obtain ⟨base, below⟩ := mem_filter.mp member
      exact mem_Icc.mpr ⟨positive p base, (Nat.le_floor_iff (by linarith only [switchLarge])).mpr below⟩
    have natural := card_le_card contained
    rw [Nat.card_Icc] at natural
    norm_num at natural
    exact (Nat.cast_le.mpr natural).trans (Nat.floor_le (by linarith only [switchLarge]))
  have marksCard : (marks.card : ℝ) ≤ 1.058 * markCap / log markCap :=
    (tail_prime_finset_card_le marks markCapPositive.le (fun q member =>
      ⟨(markSupport q member).1, (markSupport q member).2.2⟩)).trans
      (tail_distribution_primeCount_large markCapLarge markCapLog)
  have smallBound : (∑ p ∈ small, fiber p) ≤ switch^2 * (1.058 * markCap / log markCap) := by
    calc
      _ ≤ ∑ _ ∈ small, switch * (1.058 * markCap / log markCap) := by
        apply sum_le_sum
        intro p member
        unfold fiber
        exact mul_le_mul ((countSmaller p).trans (mem_filter.mp member).2)
          ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans marksCard)
          (Nat.cast_nonneg _) (by linarith only [switchLarge])
      _ = (small.card : ℝ) * (switch * (1.058 * markCap / log markCap)) := by simp [nsmul_eq_mul]
      _ ≤ switch * (switch * (1.058 * markCap / log markCap)) :=
        mul_le_mul_of_nonneg_right smallCard (by positivity)
      _ = _ := by ring
  have largeFiber (p : ℕ) (member : p ∈ large) :
      fiber p ≤ (1.058 * height / log exteriorCutoff) * (1 / (p : ℝ)^2) := by
    have realPositive : (0 : ℝ) < p := Nat.cast_pos.mpr (positive p (mem_filter.mp member).1)
    have pCubePositive : (0 : ℝ) < (p : ℝ)^3 := pow_pos realPositive _
    let cap := height / (p : ℝ)^3
    have capNonneg : 0 ≤ cap := div_nonneg heightNonneg pCubePositive.le
    have support (q : ℕ) (hq : q ∈ possible p) : q.Prime ∧ (q : ℝ) ≤ cap := by
      obtain ⟨inMarks, cubic⟩ := mem_filter.mp hq
      exact ⟨(markSupport q inMarks).1, (le_div_iff₀ pCubePositive).mpr cubic⟩
    by_cases nonempty : (possible p).Nonempty
    · obtain ⟨q, present⟩ := nonempty
      have capLower := (markSupport q (mem_filter.mp present).1).2.1.le.trans (support q present).2
      have capLog := log_le_log outsidePositive capLower
      have count := (tail_prime_finset_card_le (possible p) capNonneg support).trans
        (tail_distribution_primeCount_large (outsideLarge.trans capLower) (outsideLog.trans capLog))
      have divided := count.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1.058 * cap) logPositive capLog)
      unfold fiber
      calc
        _ ≤ (p : ℝ) * (1.058 * cap / log exteriorCutoff) :=
          mul_le_mul (countSmaller p) divided (Nat.cast_nonneg _) realPositive.le
        _ = _ := by unfold cap; field_simp [realPositive.ne', logPositive.ne'] <;> ring
    · unfold fiber
      rw [show possible p = ∅ from not_nonempty_iff_eq_empty.mp nonempty,
        card_empty, Nat.cast_zero, mul_zero]
      positivity
  have largeBound : (∑ p ∈ large, fiber p) ≤ (1.058 * height / log exteriorCutoff) * (2 / switch) := by
    have reciprocals := tail_distribution_inverseSquare_le large switchLarge
      (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
    exact (sum_le_sum largeFiber).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left reciprocals (by positivity))
  have split := sum_filter_add_sum_filter_not predecessors (fun p : ℕ => (p : ℝ) ≤ switch) fiber
  unfold tailMarkedTriples
  simp only [card_sigma, card_product, Nat.cast_sum, Nat.cast_mul]
  change (∑ p ∈ predecessors, fiber p) ≤ _
  rw [← split]
  exact add_le_add smallBound largeBound

#print axioms tail_marked_triples_card_le

end UnifiedSievePilot
