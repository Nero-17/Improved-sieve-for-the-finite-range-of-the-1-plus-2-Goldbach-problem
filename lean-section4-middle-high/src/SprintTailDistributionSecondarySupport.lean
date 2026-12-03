import SprintTailDistributionActualBlockPrice
import SprintTailDistributionSecondaryCount

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The actual draw has at most the common secondary count. Untested and
tested words use the unchanged original root and marked definitions. -/
theorem tailDistributionSecondary_count_actual [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    (∑ block ∈ (tailDistributionPhysicalBlockList N 1 sample).toFinset,
        ((block.2.length : ℝ) + 1)) +
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
          ((block.2.length : ℝ) + 1)) / 2 ≤ exp (0.476 * log (N : ℝ)) + 1 := by
  let length := log (N : ℝ)
  let z := exp ((3 / 32) * length)
  let height := exp (0.476 * length)
  let coordinates := ordinaryPrimePrefix ⌊z⌋₊
  let effective : ℝ := (19 / 40) / 0.9986
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [tail]
  have activeCutoff : exp (effective * length) ≤ height := by
    apply exp_le_exp.mpr
    unfold effective length
    linarith only [lengthNonnegative]
  have zCutoff : z ≤ height := exp_le_exp.mpr (by linarith only [lengthNonnegative])
  have lastSide (mark : ℕ) (markPositive : 0 < mark) (block : List ℕ × List ℕ)
      (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
      ∃ last ∈ coordinates, ∃ earlier, block.1 = earlier ++ [last] ∧
        ∀ child : ℕ, 1 ≤ child → child ≤ last →
          (((mark * block.1.prod * child : ℕ) : ℝ)) ≤ exp (effective * length) := by
    unfold tailDistributionPhysicalBlockList at member
    by_cases root : mark = 1
    · rw [if_pos root] at member
      exact tail_actual_terminal_block_modulus tail markPositive .lower sample unit member
    · rw [if_neg root] at member
      exact tail_actual_terminal_block_modulus tail markPositive .upper sample unit member
  apply tailDistributionSecondary_count (by linarith only [tail]) sample (exp_pos _).le
  intro mark markMember
  have marked : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N := mem_insert.mp markMember
  have markPositive : 0 < mark := by
    rcases marked with rfl | exterior
    · decide
    · exact (tail_distribution_lowMark_support exterior).1.pos
  apply tailDistributionAcceptedWords_cutoff (by linarith only [tail]) sample
  · rcases marked with rfl | exterior
    · exact one_le_exp_iff.mpr (by positivity)
    · exact (tail_distribution_lowMark_support exterior).2.2.trans
        (exp_le_exp.mpr (by linarith only [lengthNonnegative]))
  · intro root p hp
    rw [root, one_mul]
    have bound := (Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
    exact bound.trans zCutoff
  · intro block member
    obtain ⟨last, lastMember, earlier, split, cap⟩ := lastSide mark markPositive block member
    have lastPrime := (mem_filter.mp lastMember).2.2
    exact (by simpa only [mul_one] using cap 1 (by decide) lastPrime.one_le :
      ((mark * block.1.prod : ℕ) : ℝ) ≤ exp (effective * length)).trans activeCutoff
  · intro block member p child
    obtain ⟨last, _, earlier, split, cap⟩ := lastSide mark markPositive block member
    have combined := (tail_rosserBlock_terminal_support _ member).2.1
    have sorted := (pairwise_sort coordinates (· ≥ ·)).sublist combined
    have lastIn : last ∈ block.1 := by rw [split]; simp
    have before : p ≤ last := (List.pairwise_append.mp sorted).2.2 last lastIn p child
    have pMember : p ∈ coordinates := (mem_sort (fun (a b : ℕ) => a ≥ b)).mp
      (combined.subset (List.mem_append_right _ child))
    have pPrime := (mem_filter.mp pMember).2.2
    have charge := (cap p pPrime.one_le before).trans activeCutoff
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using charge

#print axioms tailDistributionSecondary_count_actual

end
end UnifiedSievePilot
