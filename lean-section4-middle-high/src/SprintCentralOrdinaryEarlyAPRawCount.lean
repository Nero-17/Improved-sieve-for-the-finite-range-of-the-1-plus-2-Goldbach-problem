import SprintCentralOrdinaryEarlyAPBody
import SprintTailDistributionSecondaryCount

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

/-- The secondary count uses each raw accepted progression once across
the original root and marked columns. -/
theorem centralEarly_secondary_count {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    (∑ block ∈ (tailDistributionPhysicalBlockList N 1 sample).toFinset, ((block.2.length : ℝ) + 1)) +
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
          ((block.2.length : ℝ) + 1)) / 2 ≤ exp (0.477 * log (N : ℝ)) + 1 := by
  let length := log (N : ℝ)
  let height := exp (0.477 * length)
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have cutoff : exp ((centralEarlyTestedSlope : ℝ) * length - 2.9) ≤ height := by
    apply exp_le_exp.mpr
    unfold length
    norm_num [centralEarlyTestedSlope]
    linarith only [lengthNonnegative]
  have byMark (mark : ℕ) (positive : 0 < mark) (block : List ℕ × List ℕ)
      (member : block ∈ tailDistributionPhysicalBlockList N mark sample) (child : ℕ)
      (eligible : child = 1 ∨ child ∈ block.2) : ((mark * block.1.prod * child : ℕ) : ℝ) ≤ height := by
    obtain ⟨r, _, earlier, split, _, price, _⟩ := centralEarly_terminal_body lower upper positive sample unit member
    exact (price child eligible).trans cutoff
  apply tailDistributionSecondary_count (by linarith only [lower]) sample (exp_pos _).le
  intro mark present
  have eligible := mem_insert.mp present
  have positive : 0 < mark := by
    rcases eligible with rfl | exterior
    · decide
    · exact (tail_distribution_lowMark_support exterior).1.pos
  apply tailDistributionAcceptedWords_cutoff (by linarith only [lower]) sample
  · rcases eligible with rfl | exterior
    · exact one_le_exp_iff.mpr (by positivity)
    · exact (tail_distribution_lowMark_support exterior).2.2.trans
        (exp_le_exp.mpr (by linarith only [lengthNonnegative]))
  · intro root p hp
    rw [root, one_mul]
    have bound := (Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
    exact bound.trans (exp_le_exp.mpr (by linarith only [lengthNonnegative]))
  · intro block member
    simpa only [mul_one] using byMark mark positive block member 1 (Or.inl rfl)
  · intro block member p child
    simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] using
      byMark mark positive block member p (Or.inr child)

#print axioms centralEarly_secondary_count

end UnifiedSievePilot
