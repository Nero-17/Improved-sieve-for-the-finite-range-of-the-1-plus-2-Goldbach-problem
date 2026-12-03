import SprintTailDistributionActualBlockPrice
import SprintTailDistributionBlockChargeSum
import SprintTailDistributionUntestedPrice
import SprintTailTerminalAuxiliary
import SprintTailTerminalSecondary

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def tailDistributionSecondaryUnit (length : ℝ) : ℝ :=
  (5 / 2 : ℝ) * (2 + (4 / 5) * length^2 + (exp ((3 / 32) * length) + 514) * length / 4) +
    (exp ((3 / 32) * length) + 514) * length / 4

set_option linter.concreteInstances false in
set_option maxHeartbeats 1800000 in
/-- The physical terminal block costs the full last-prime mass for its main
term and its actual separate word count for the secondary term. -/
theorem tailDistributionEachBlock_bound [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (even : Even N)
    (eligible : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    |tailDistributionBlockError N mark ∅ block| ≤
      (5 / 2 : ℝ) * tailDistributionMainRate N * sprintTailTerminalChildMass
        (tailLastPrimeChildren (block.1.getLastD 0)) +
      ((block.2.length : ℝ) + 1) * tailDistributionSecondaryUnit (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let z := exp ((3 / 32) * length)
  let coordinates := ordinaryPrimePrefix ⌊z⌋₊
  let extra := sprintTailTerminalAuxiliary z mark
  let effective : ℝ := (19 / 40) / 0.9986
  have lengthNonneg : 0 ≤ log (N : ℝ) := by linarith only [tail]
  have zLarge : 7 ≤ z := (by norm_num : (7 : ℝ) ≤ 10^11).trans
    (sprintTailOrdinaryCutoffExp_large (logCutoff := (3 / 32) * length) (by linarith only [tail]))
  have physicalMark : mark = 1 ∨ mark.Prime ∧ 7 < mark ∧ z < (mark : ℝ) := by
    rcases eligible with root | marked
    · exact Or.inl root
    · have facts := tail_distribution_lowMark_support marked
      have size : (7 : ℝ) < mark := zLarge.trans_lt facts.2.1
      exact Or.inr ⟨facts.1, by exact_mod_cast size, facts.2.1⟩
  have auxiliaryPrime : ∀ p ∈ (∅ : Finset ℕ) ∪ extra, p.Prime := by
    rw [empty_union]
    exact fun p hp => sprintTailTerminalAuxiliary_prime hp
  have covered : ordinaryActiveHead N ∪ coordinates ⊆ (∅ : Finset ℕ) ∪ extra := by
    rw [empty_union, ← union_empty coordinates]
    apply sprintTailTerminalAuxiliary_support zLarge
    intro p hp
    rw [union_empty] at hp
    obtain ⟨bound, _, prime⟩ := mem_filter.mp hp
    exact ⟨prime, Or.inl ((Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp bound)))⟩
  have markCovered : mark ≠ 1 → mark ∈ (∅ : Finset ℕ) ∪ extra := by
    rw [empty_union]
    intro nonroot
    exact sprintTailTerminalAuxiliary_mem (physicalMark.resolve_left nonroot).1 (Or.inr rfl)
  have evidence : ∃ last ∈ coordinates, ∃ earlier,
      block.1 = earlier ++ [last] ∧
      sprintTailTerminalChildMass block.2.toFinset ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) ∧
      |tailDistributionBlockError N mark ∅ block| ≤
        (5 / 2 : ℝ) * sprintTailTerminalCharacterPrice N ((∅ : Finset ℕ) ∪ extra)
          (effective * length + log 105) * sprintTailTerminalChildMass block.2.toFinset +
          ((block.2.length : ℝ) + 1) * ((extra.card : ℝ) * (length / 4)) := by
    unfold tailDistributionPhysicalBlockList at member
    by_cases root : mark = 1
    · rw [ite_eq_left root] at member
      exact tail_actual_terminal_block_price tail even physicalMark .lower sample unit ∅ extra auxiliaryPrime covered
        markCovered member
    · rw [ite_eq_right root] at member
      exact tail_actual_terminal_block_price tail even physicalMark .upper sample unit ∅ extra auxiliaryPrime covered
        markCovered member
  obtain ⟨last, inCoordinates, earlier, split, massUpper, price⟩ := evidence
  have key : block.1.getLastD 0 = last := by rw [split, tail_lastD_snoc]
  have childFacts (p : ℕ) (hp : p ∈ block.2.toFinset) : 3 ≤ p := by
    have structural := (tail_rosserBlock_terminal_support _ member).2.1
    have found := (mem_sort (fun (a b : ℕ) => a ≥ b)).mp
      (structural.subset (List.mem_append_right _ (List.mem_toFinset.mp hp)))
    have pLarge := (mem_filter.mp found).2.1
    omega
  have childNonneg : 0 ≤ sprintTailTerminalChildMass block.2.toFinset := by
    unfold sprintTailTerminalChildMass
    apply add_nonneg (abs_nonneg _)
    apply sum_nonneg
    intro p hp
    unfold ordinaryPrimeDensity
    have pl : (3 : ℝ) ≤ p := by exact_mod_cast childFacts p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith only [pl])).mpr (by linarith only [pl]))
  have actualSize : sprintTailTerminalChildMass block.2.toFinset ≤ (block.2.length : ℝ) + 1 := by
    apply (sprintTailTerminal_childMass_le_card childFacts).trans
    exact add_le_add (Nat.cast_le.mpr (List.toFinset_card_le block.2)) le_rfl
  have counted := sprintTailTerminalAuxiliary_union_card (exp_pos ((3 / 32) * length)).le mark
    (bases := (∅ : Finset ℕ)) (by simp)
  have extraCount : (extra.card : ℝ) ≤ z + 514 := by simpa [extra] using counted
  have cap := sprintTailTerminal_characterPrice_at_level ((∅ : Finset ℕ) ∪ extra) tail
    (show 0.475 ≤ effective by norm_num [effective])
  let correction : ℝ := 2 + (4 / 5) * length^2 + (z + 514) * (length / 4)
  have correctionNonnegative : 0 ≤ correction := by unfold correction; positivity
  have rateNonnegative : 0 ≤ tailDistributionMainRate N := by unfold tailDistributionMainRate; positivity
  have spectralCap : sprintTailTerminalCharacterPrice N ((∅ : Finset ℕ) ∪ extra)
      (effective * length + log 105) ≤ tailDistributionMainRate N + correction := by
    refine cap.trans ?_
    have compare := mul_le_mul_of_nonneg_right counted (show 0 ≤ length / 4 by positivity)
    unfold correction tailDistributionMainRate
    change sqrt (N : ℝ) * (1.06 * ((50 / 193) * effective * length)) + 2 + (4 / 5) * length^2 + _ ≤ _
    linarith only [compare]
  rw [key]
  refine price.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left spectralCap (by norm_num)) childNonneg)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right extraCount (by positivity)) (by positivity))).trans ?_)
  calc
    _ = (5 / 2 : ℝ) * tailDistributionMainRate N * sprintTailTerminalChildMass block.2.toFinset +
        (5 / 2 : ℝ) * correction * sprintTailTerminalChildMass block.2.toFinset +
        ((block.2.length : ℝ) + 1) * ((z + 514) * (length / 4)) := by ring
    _ ≤ (5 / 2 : ℝ) * tailDistributionMainRate N * sprintTailTerminalChildMass (tailLastPrimeChildren last) +
        (5 / 2 : ℝ) * correction * ((block.2.length : ℝ) + 1) +
        ((block.2.length : ℝ) + 1) * ((z + 514) * (length / 4)) := by
      gcongr
    _ = _ := by unfold tailDistributionSecondaryUnit correction z length; ring

#print axioms tailDistributionEachBlock_bound

end
end UnifiedSievePilot
