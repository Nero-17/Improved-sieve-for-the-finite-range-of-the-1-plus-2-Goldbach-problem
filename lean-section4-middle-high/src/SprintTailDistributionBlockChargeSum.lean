import SprintTailDistributionPhysicalFibers

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

theorem tail_lastD_snoc (word : List ℕ) (last : ℕ) :
    (word ++ [last]).getLastD 0 = last := by
  induction word with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons r tail => simpa [List.getLastD] using ih

/-- Transfer the actual block budget into disjoint last-tested fibers,
while preserving any independently accounted secondary block charges. -/
theorem tailDistributionBlockChargeSum [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (tail : 280 ≤ log (N : ℝ)) (positiveMark : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    (value secondary : (List ℕ × List ℕ) → ℝ) (primary : ℕ → ℝ)
    (pointBound : ∀ block ∈ tailDistributionPhysicalBlockList N mark sample,
      |value block| ≤ primary (block.1.getLastD 0) + secondary block) :
    |∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset, value block| ≤
      (∑ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊,
        ((tailDistributionPreviousFiber N mark last sample).card : ℝ) * primary last) +
      ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset, secondary block := by
  let source := (tailDistributionPhysicalBlockList N mark sample).toFinset
  let key : (List ℕ × List ℕ) → ℕ := fun block => block.1.getLastD 0
  let coords := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  have maps : ∀ block ∈ source, key block ∈ coords := by
    intro block member
    obtain ⟨last, lastMember, earlier, split, _⟩ := tail_distribution_physical_rank_support
      tail positiveMark sample unit (List.mem_toFinset.mp member)
    simpa only [key, split, tail_lastD_snoc] using lastMember
  have fibers (last : ℕ) : source.filter (fun block => key block = last) =
      tailDistributionLastFiber N mark last sample := by
    ext block
    rw [mem_filter]
    constructor
    · rintro ⟨member, designated⟩
      obtain ⟨physicalLast, _, earlier, split, drop, _⟩ := tail_distribution_physical_rank_support
        tail positiveMark sample unit (List.mem_toFinset.mp member)
      have equality : physicalLast = last := by simpa only [key, split, tail_lastD_snoc] using designated
      exact mem_filter.mpr ⟨member, by simpa only [drop, equality] using split⟩
    · intro member
      obtain ⟨inside, split⟩ := mem_filter.mp member
      exact ⟨inside, by unfold key; rw [split, tail_lastD_snoc]⟩
  have grouped : (∑ block ∈ source, primary (key block)) =
      ∑ last ∈ coords, ((tailDistributionPreviousFiber N mark last sample).card : ℝ) * primary last := by
    rw [← sum_fiberwise_of_maps_to (g := key) (t := coords) maps (fun block => primary (key block))]
    apply sum_congr rfl
    intro last _
    rw [fibers, tailDistributionPreviousFiber_card, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro block member
    have included : block ∈ source.filter (fun entry => key entry = last) := (fibers last).symm ▸ member
    exact congrArg primary (mem_filter.mp included).2
  change |∑ block ∈ source, value block| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun block member =>
    pointBound block (List.mem_toFinset.mp member))).trans_eq ?_)
  rw [sum_add_distrib, grouped]

#print axioms tailDistributionBlockChargeSum

end
end UnifiedSievePilot
