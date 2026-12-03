import SprintTailDistributionPhysicalRank

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The actual block fiber at a given last tested prime. -/
def tailDistributionLastFiber (N mark last : ℕ) (sample : ℕ → ℝ) : Finset (List ℕ × List ℕ) :=
  (tailDistributionPhysicalBlockList N mark sample).toFinset.filter fun block =>
    block.1 = block.1.dropLast ++ [last]

/-- Its occurrence count can use only the word preceding the last test. -/
def tailDistributionPreviousFiber (N mark last : ℕ) (sample : ℕ → ℝ) : Finset (List ℕ) :=
  (tailDistributionLastFiber N mark last sample).image fun block => block.1.dropLast

private theorem tail_map_nodup_key_injective {α β : Type*} (f : α → β) {items : List α}
    (keys : (items.map f).Nodup) {left right : α} (inLeft : left ∈ items) (inRight : right ∈ items)
    (same : f left = f right) : left = right := by
  induction items with
  | nil => simp at inLeft
  | cons head rest ih =>
    obtain ⟨notHead, nodupRest⟩ := List.nodup_cons.mp keys
    rcases List.mem_cons.mp inLeft with rfl | leftRest
    · rcases List.mem_cons.mp inRight with rfl | rightRest
      · rfl
      · have seen : f right ∈ rest.map f := List.mem_map_of_mem rightRest
        exact False.elim (notHead (by simpa only [← same] using seen))
    · rcases List.mem_cons.mp inRight with rfl | rightRest
      · have seen : f left ∈ rest.map f := List.mem_map_of_mem leftRest
        exact False.elim (notHead (by simpa only [same] using seen))
      · exact ih nodupRest leftRest rightRest

theorem tailDistributionPreviousFiber_card (N mark last : ℕ) (sample : ℕ → ℝ) :
    (tailDistributionPreviousFiber N mark last sample).card =
      (tailDistributionLastFiber N mark last sample).card := by
  unfold tailDistributionPreviousFiber
  apply card_image_of_injOn
  intro first firstMember second secondMember same
  obtain ⟨firstBlock, firstEnd⟩ := mem_filter.mp firstMember
  obtain ⟨secondBlock, secondEnd⟩ := mem_filter.mp secondMember
  change first.1.dropLast = second.1.dropLast at same
  have equal : first.1 = second.1 := by rw [firstEnd, secondEnd, same]
  refine tail_map_nodup_key_injective Prod.fst ?_ (List.mem_toFinset.mp firstBlock)
    (List.mem_toFinset.mp secondBlock) equal
  unfold tailDistributionPhysicalBlockList
  exact tail_terminalWords_nodup _ (sort_nodup _ _)

/-- Fixing the last coordinate transports an actual predecessor fiber to a
rank-restricted squarefree word family. -/
theorem tailDistributionPreviousFiber_support [GeneralizedRiemannHypothesis]
    {N mark last : ℕ} (tail : 280 ≤ log (N : ℝ)) (positiveMark : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {earlier : List ℕ} (member : earlier ∈ tailDistributionPreviousFiber N mark last sample) :
    earlier ∈ ordinaryPhysicalDivisors (log (N : ℝ)) ∧
    earlier.toFinset ⊆ tailDistributionPredecessors (log (N : ℝ)) last ∧
    (if mark = 1 then earlier.length % 2 = 1 else earlier.length % 2 = 0) ∧
    ((mark * earlier.prod : ℕ) : ℝ) <
      exp (((19 / 40) / 0.9986) * log (N : ℝ) -
        (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
          (1 - sample last / ((last : ℝ) - 1))) ∧
    (13 ≤ last → ((mark * earlier.prod : ℕ) : ℝ) * (last : ℝ)^3 <
      exp (((19 / 40) / 0.9986) * log (N : ℝ))) := by
  obtain ⟨block, inFiber, rfl⟩ := mem_image.mp member
  obtain ⟨inBlocks, endAtLast⟩ := mem_filter.mp inFiber
  obtain ⟨actualLast, _, before, split, earlierEq, word, subset, parity, charged, cubic⟩ :=
    tail_distribution_physical_rank_support tail positiveMark sample unit (List.mem_toFinset.mp inBlocks)
  have equalLast : actualLast = last := by
    have equal := split.symm.trans endAtLast
    rw [← earlierEq] at equal
    have same := congrArg List.reverse equal
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq, and_true] using same
  subst actualLast
  rw [← earlierEq]
  exact ⟨word, subset, parity, charged, cubic⟩

/-- Exterior marks form disjoint fibers, even when they share the same
preceding sieving word. -/
def tailDistributionMarkedFiber (N last : ℕ) (sample : ℕ → ℝ) : Finset (ℕ × List ℕ) :=
  ((ordinaryPrunedLowMarkIndices N).sigma (fun mark => tailDistributionPreviousFiber N mark last sample)).image
    (fun tag : Σ _ : ℕ, List ℕ => (tag.1, tag.2))

theorem tailDistributionMarkedFiber_card (N last : ℕ) (sample : ℕ → ℝ) :
    (tailDistributionMarkedFiber N last sample).card =
      ∑ mark ∈ ordinaryPrunedLowMarkIndices N, (tailDistributionLastFiber N mark last sample).card := by
  unfold tailDistributionMarkedFiber
  rw [card_image_of_injective _ (fun left right equal => by cases left; cases right; cases equal; rfl), card_sigma]
  exact sum_congr rfl (fun mark _ => tailDistributionPreviousFiber_card N mark last sample)

theorem tailDistributionMarkedFiber_mem {N last mark : ℕ} {sample : ℕ → ℝ} {earlier : List ℕ} :
    (mark, earlier) ∈ tailDistributionMarkedFiber N last sample ↔
      mark ∈ ordinaryPrunedLowMarkIndices N ∧ earlier ∈ tailDistributionPreviousFiber N mark last sample := by
  unfold tailDistributionMarkedFiber
  constructor
  · intro member
    obtain ⟨⟨q, word⟩, previous, equal⟩ := mem_image.mp member
    cases equal
    exact mem_sigma.mp previous
  · intro member
    exact mem_image.mpr ⟨⟨mark, earlier⟩, mem_sigma.mpr member, rfl⟩

#print axioms tailDistributionPreviousFiber_support
#print axioms tailDistributionMarkedFiber_card

end
end UnifiedSievePilot
