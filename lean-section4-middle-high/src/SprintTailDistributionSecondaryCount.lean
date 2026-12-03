import SprintTailDistributionRawCount

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The weighted terminal secondary count is paid by the jointly distinct
root and marked raw words. Each mark is the unique factor above the sieve cutoff. -/
theorem tailDistributionSecondary_count {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (sample : ℕ → ℝ) {height : ℝ} (heightNonnegative : 0 ≤ height)
    (cutoff : ∀ mark ∈ insert 1 (ordinaryPrunedLowMarkIndices N),
      ∀ word ∈ tailDistributionAcceptedWords N mark sample,
        ((mark * word.prod : ℕ) : ℝ) ≤ height) :
    (∑ block ∈ (tailDistributionPhysicalBlockList N 1 sample).toFinset,
        ((block.2.length : ℝ) + 1)) +
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
          ((block.2.length : ℝ) + 1)) / 2 ≤ height + 1 := by
  let marks := ordinaryPrunedLowMarkIndices N
  let family := fun mark => tailDistributionAcceptedWords N mark sample
  let tagged := (insert 1 marks).sigma family
  let flattened := tagged.image (fun tag : Σ _ : ℕ, List ℕ => (tag.1, tag.2))
  have membership {entry : ℕ × List ℕ} (present : entry ∈ flattened) :
      entry.1 ∈ insert 1 marks ∧ entry.2 ∈ family entry.1 := by
    obtain ⟨⟨mark, word⟩, tag, equal⟩ := mem_image.mp present
    cases equal
    exact mem_sigma.mp tag
  have keying := sprintTailTerminal_distinctProduct_card (length := log (N : ℝ)) flattened
    (fun entry present => (mem_filter.mp (membership present).2).1)
    (fun entry present => by
      rcases mem_insert.mp (membership present).1 with root | marked
      · exact Or.inl root
      · have marks := tail_distribution_lowMark_support marked
        exact Or.inr ⟨marks.1, marks.2.1⟩)
    heightNonnegative (fun entry present => cutoff entry.1 (membership present).1 entry.2 (membership present).2)
  have oneNotMark : 1 ∉ marks := fun h => (tail_distribution_lowMark_support h).1.ne_one rfl
  have cardEq : (flattened.card : ℝ) = (family 1).card + ∑ mark ∈ marks, ((family mark).card : ℝ) := by
    unfold flattened tagged
    rw [card_image_of_injective _ (fun a b same => by cases a; cases b; cases same; rfl), card_sigma,
      sum_insert oneNotMark]
    push_cast
    rfl
  have markedPositive : 0 ≤ ∑ mark ∈ marks, ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
      ((block.2.length : ℝ) + 1) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have unweighted := div_le_self markedPositive (show (1 : ℝ) ≤ 2 by norm_num)
  calc
    _ ≤ (family 1).card + ∑ mark ∈ marks, ((family mark).card : ℝ) := by
      apply add_le_add (tailDistributionAcceptedWords_blocks_card lengthPositive sample)
      exact unweighted.trans (sum_le_sum fun mark _ => tailDistributionAcceptedWords_blocks_card lengthPositive sample)
    _ = (flattened.card : ℝ) := cardEq.symm
    _ ≤ _ := keying

#print axioms tailDistributionSecondary_count

end
end UnifiedSievePilot
