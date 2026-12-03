import SprintCentralOrdinaryEarlyOrderedCover

namespace UnifiedSievePilot

open Finset

attribute [local irreducible] centralEarlyPairBlock

theorem centralEarly_nonnegative_sum_cover {α β : Type} [DecidableEq β]
    (cells : List α) (support : α → Finset β) (weight : β → ℝ)
    (nonnegative : ∀ point, 0 ≤ weight point)
    {actual : Finset β} (cover : ∀ point ∈ actual, ∃ cell ∈ cells, point ∈ support cell) :
    (∑ point ∈ actual, weight point) ≤ (cells.map fun cell => ∑ point ∈ support cell, weight point).sum := by
  induction cells generalizing actual with
  | nil =>
    have empty : actual = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro point member
      simpa using cover point member
    simp [empty]
  | cons first rest recurse =>
    let initial := actual ∩ support first
    let remaining := actual \ support first
    have partition : initial ∪ remaining = actual := by
      ext point
      simp only [initial, remaining, mem_union, mem_inter, mem_sdiff]
      tauto
    have disjoint : Disjoint initial remaining := by
      apply Finset.disjoint_left.mpr
      intro point inFirst inLast
      exact (mem_sdiff.mp inLast).2 (mem_inter.mp inFirst).2
    have initialLe : (∑ point ∈ initial, weight point) ≤ ∑ point ∈ support first, weight point :=
      sum_le_sum_of_subset_of_nonneg (inter_subset_right : actual ∩ support first ⊆ support first)
        (fun point _ _ => nonnegative point)
    have restCover : ∀ point ∈ remaining, ∃ cell ∈ rest, point ∈ support cell := by
      intro point member
      obtain ⟨inside, after⟩ := mem_sdiff.mp member
      obtain ⟨cell, cases, located⟩ := cover point inside
      rcases List.mem_cons.mp cases with rfl | inTail
      · exact (after located).elim
      · exact ⟨cell, inTail, located⟩
    rw [← partition, sum_union disjoint, List.map_cons, List.sum_cons]
    exact add_le_add initialLe (recurse restCover)

def centralEarlyOrderedPairSet (first second : Finset ℕ) : Finset (ℕ × ℕ) :=
  (first ×ˢ second).filter fun pair => pair.1 < pair.2

theorem centralEarlyOrderedPairSet_mem {first second : Finset ℕ} {p s : ℕ} :
    (p, s) ∈ centralEarlyOrderedPairSet first second ↔ p ∈ first ∧ s ∈ second ∧ p < s := by
  simp only [centralEarlyOrderedPairSet, mem_filter, mem_product, and_assoc]

theorem centralEarlyOrderedPairSet_sum (first second : Finset ℕ) (weight : ℕ × ℕ → ℝ) :
    (∑ pair ∈ centralEarlyOrderedPairSet first second, weight pair) =
      ∑ p ∈ first, ∑ s ∈ second.filter (p < ·), weight (p, s) := by
  simp only [centralEarlyOrderedPairSet, Finset.sum_filter, Finset.sum_product]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem centralEarlyOldPairs_cover_sum {last : ℕ} (lastLarge : 2 ≤ last)
    (primes : Finset ℕ) (primeSupport : ∀ p ∈ primes, p.Prime ∧ last < p ∧ p ≤ 4603)
    (weight : ℕ × ℕ → ℝ) (nonnegative : ∀ pair, 0 ≤ weight pair) :
    (∑ p ∈ primes, ∑ s ∈ primes.filter (p < ·), weight (p, s)) ≤
      ((centralEarlyPairBoxes (centralEarlyPairIntervals last)).map fun box =>
        ∑ p ∈ centralEarlyPairBlock box.1.1 box.1.2,
          ∑ s ∈ (centralEarlyPairBlock box.2.1 box.2.2).filter (p < ·), weight (p, s)).sum := by
  let blockPairs (box : (ℕ × ℕ) × (ℕ × ℕ)) :=
    centralEarlyOrderedPairSet (centralEarlyPairBlock box.1.1 box.1.2)
      (centralEarlyPairBlock box.2.1 box.2.2)
  have cover :
      ∀ pair ∈ centralEarlyOrderedPairSet primes primes,
        ∃ box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals last), pair ∈ blockPairs box := by
    rintro ⟨p, s⟩ member
    obtain ⟨support, order⟩ := mem_filter.mp member
    obtain ⟨left, right⟩ := mem_product.mp support
    obtain ⟨box, present, inFirst, inSecond⟩ := centralEarlyPairBoxes_cover (primeSupport p left).1
      (primeSupport s right).1 lastLarge (primeSupport p left).2.1 order (primeSupport s right).2.2
    refine ⟨box, present, ?_⟩
    unfold blockPairs
    rw [centralEarlyOrderedPairSet_mem]
    exact ⟨inFirst, inSecond, order⟩
  have bound := centralEarly_nonnegative_sum_cover _ blockPairs weight nonnegative cover
  convert bound using 1
  · exact (centralEarlyOrderedPairSet_sum _ _ _).symm
  · simp only [blockPairs, centralEarlyOrderedPairSet_sum]

private theorem centralEarly_map_sum_le {α : Type} {first second : α → ℝ}
    (cells : List α) (pointwise : ∀ cell ∈ cells, first cell ≤ second cell) :
    (cells.map first).sum ≤ (cells.map second).sum := by
  induction cells with
  | nil => simp
  | cons cell rest recurse =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (pointwise cell (List.mem_cons_self ..))
      (recurse (fun item member => pointwise item (List.mem_cons_of_mem _ member)))

/-- Sum the pointwise old-pair costs over the actual finite predecessor set. -/
theorem centralEarlyFrozenOldSum_le {last : ℕ} (lastLarge : 2 ≤ last)
    (primes : Finset ℕ) (primeSupport : ∀ p ∈ primes, p.Prime ∧ last < p ∧ p ≤ 4603)
    (price : ℕ × ℕ → ℝ) (nonnegative : ∀ pair, 0 ≤ price pair)
    (rateNonnegative : ∀ left right : ℕ, 0 ≤ centralEarlyFrozenBoxRate last ∧
      0 ≤ centralEarlyFrozenCubeRate last right ∧ 0 ≤ centralEarlyFrozenHarmonicRate last left right)
    (pointwise : ∀ box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals last),
      ∀ p ∈ centralEarlyPairBlock box.1.1 box.1.2,
      ∀ s ∈ centralEarlyPairBlock box.2.1 box.2.2,
        price (p, s) ≤ centralEarlyFrozenBoxRate last ∧
        price (p, s) ≤ centralEarlyFrozenCubeRate last box.2.2 * ((s : ℝ)⁻¹)^3 ∧
        price (p, s) ≤ centralEarlyFrozenHarmonicRate last box.1.2 box.2.2 *
          ((p : ℝ)⁻¹ * (s : ℝ)⁻¹)) :
    (∑ p ∈ primes, ∑ s ∈ primes.filter (p < ·), price (p, s)) ≤ 2 * centralEarlyFrozenOldPairs last := by
  classical
  refine (centralEarlyOldPairs_cover_sum lastLarge primes primeSupport price nonnegative).trans ?_
  have each :
      ∀ box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals last),
        (∑ p ∈ centralEarlyPairBlock box.1.1 box.1.2,
          ∑ s ∈ (centralEarlyPairBlock box.2.1 box.2.2).filter (p < ·), price (p, s)) ≤
          centralEarlyFrozenBox last box := by
    rintro ⟨left, right⟩ present
    let first := centralEarlyPairBlock left.1 left.2
    let second := centralEarlyPairBlock right.1 right.2
    obtain ⟨boxNN, cubeNN, harmonicNN⟩ := rateNonnegative left.2 right.2
    have owned (p : ℕ) (hp : p ∈ first) (s : ℕ) (hs : s ∈ second) :=
      pointwise (left, right) present p hp s hs
    by_cases diagonal : left = right
    · subst right
      let allPrimes := centralEarlyPairBlockList left.1 left.2
      have allPrimesSet : allPrimes.toFinset = first := centralEarlyPairBlockList_toFinset _ _
      have emptyIff : allPrimes.isEmpty = true ↔ first = ∅ := by
        rw [← allPrimesSet]
        cases allPrimes <;> simp
      have formula : centralEarlyFrozenBox last (left, left) = centralEarlyFrozenDiagonal last left := by
        simp [centralEarlyFrozenBox]
      rw [formula]
      by_cases empty : allPrimes.isEmpty = true
      · have emptyBlock := emptyIff.mp empty
        change (∑ p ∈ first, ∑ s ∈ first.filter (p < ·), price (p, s)) ≤ _
        rw [emptyBlock]
        unfold centralEarlyFrozenDiagonal
        dsimp only
        rw [ite_eq_left empty]
        simp
      · have nonempty : first.Nonempty := nonempty_iff_ne_empty.mpr (fun e => empty (emptyIff.mpr e))
        have positive (p : ℕ) (mem : p ∈ first) : 0 < p :=
          (by decide : 0 < 2).trans (centralEarlyPairBlock_mem.mp mem).2.1
        have bound := centralEarlyPair_diagonal_le nonempty positive boxNN cubeNN harmonicNN
          (lower := (left.2 : ℝ)⁻¹) (upper := ((left.1 : ℝ) + 1)⁻¹) (by positivity)
          (fun p hp => centralEarlyPairBlock_reciprocal_bounds hp)
          (fun p hp s hs _ => (owned p hp s hs).1)
          (fun p hp s hs _ => (owned p hp s hs).2.1)
          (fun p hp s hs _ => (owned p hp s hs).2.2)
        unfold centralEarlyFrozenDiagonal
        dsimp only
        rw [ite_eq_right empty]
        exact bound
    · have formula : centralEarlyFrozenBox last (left, right) = centralEarlyFrozenRectangle last left right := by
        simp [centralEarlyFrozenBox, diagonal]
      rw [formula]
      have unfiltered :
          (∑ p ∈ first, ∑ s ∈ second.filter (p < ·), price (p, s)) ≤
            ∑ p ∈ first, ∑ s ∈ second, price (p, s) := by
        exact sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun s _ _ => nonnegative (p, s))
      exact unfiltered.trans (centralEarlyPair_rectangle_le cubeNN (lower := (right.2 : ℝ)⁻¹)
        (upper := ((right.1 : ℝ) + 1)⁻¹) (by positivity)
        (fun p hp => centralEarlyPairBlock_reciprocal_bounds hp)
        (fun p hp s hs => (owned p hp s hs).1)
        (fun p hp s hs => (owned p hp s hs).2.1)
        (fun p hp s hs => (owned p hp s hs).2.2))
  have bound := centralEarly_map_sum_le _ each
  unfold centralEarlyFrozenOldPairs
  linarith only [bound]

#print axioms centralEarlyOldPairs_cover_sum
#print axioms centralEarlyFrozenOldSum_le

end UnifiedSievePilot
