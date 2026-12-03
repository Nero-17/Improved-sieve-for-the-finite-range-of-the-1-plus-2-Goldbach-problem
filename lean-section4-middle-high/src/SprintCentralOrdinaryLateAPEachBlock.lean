import OrdinaryTerminalPrunedColumns
import SprintCentralOrdinaryLateAPActualBlock
import SprintTailDistributionEachBlock

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

set_option linter.concreteInstances false in
set_option maxHeartbeats 1800000 in
/-- The physical terminal block costs the full last-prime mass for its main
term and its actual separate word count for the secondary term. -/
theorem centralLate_eachBlock_bound [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (even : Even N)
    (eligible : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    |tailDistributionBlockError N mark ordinaryPilotPruningBases block| ≤
      (5 / 2 : ℝ) * centralLateAPMainRate N * sprintTailTerminalChildMass
        (tailLastPrimeChildren (block.1.getLastD 0)) +
      ((block.2.length : ℝ) + 1) * tailDistributionSecondaryUnit (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let z := exp ((3 / 32) * length)
  let coordinates := ordinaryPrimePrefix ⌊z⌋₊
  let extra := sprintTailTerminalAuxiliary z mark
  have lengthNonneg : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have zLarge : 7 ≤ z := (by norm_num : (7 : ℝ) ≤ 500).trans
    (centralSingleton_exp_ge500 (by change 7 ≤ (3 / 32) * log (N : ℝ); linarith only [lower]))
  have physicalMark : mark = 1 ∨ mark.Prime ∧ 7 < mark ∧ z < (mark : ℝ) := by
    rcases eligible with root | marked
    · exact Or.inl root
    · have facts := tail_distribution_lowMark_support marked
      have size : (7 : ℝ) < mark := zLarge.trans_lt facts.2.1
      exact Or.inr ⟨facts.1, by exact_mod_cast size, facts.2.1⟩
  have auxiliaryPrime : ∀ p ∈ ordinaryPilotPruningBases ∪ extra, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with original | auxiliary
    · exact ordinaryPilotPruningBases_prime p original
    · exact sprintTailTerminalAuxiliary_prime auxiliary
  have covered : ordinaryActiveHead N ∪ coordinates ⊆ ordinaryPilotPruningBases ∪ extra := by
    apply subset_trans ?_ (subset_union_right : extra ⊆ ordinaryPilotPruningBases ∪ extra)
    rw [← union_empty coordinates]
    apply sprintTailTerminalAuxiliary_support zLarge
    intro p hp
    rw [union_empty] at hp
    obtain ⟨bound, _, prime⟩ := mem_filter.mp hp
    exact ⟨prime, Or.inl ((Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp bound)))⟩
  have markCovered : mark ≠ 1 → mark ∈ ordinaryPilotPruningBases ∪ extra := by
    intro nonroot
    exact mem_union_right _ (sprintTailTerminalAuxiliary_mem (physicalMark.resolve_left nonroot).1 (Or.inr rfl))
  have evidence : ∃ last ∈ coordinates, ∃ earlier,
      block.1 = earlier ++ [last] ∧
      sprintTailTerminalChildMass block.2.toFinset ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) ∧
      |tailDistributionBlockError N mark ordinaryPilotPruningBases block| ≤
        (5 / 2 : ℝ) * centralLateAPRate N (ordinaryPilotPruningBases ∪ extra) * sprintTailTerminalChildMass block.2.toFinset +
          ((block.2.length : ℝ) + 1) * ((extra.card : ℝ) * (length / 4)) :=
    centralLate_actual_terminal_block_price lower even physicalMark sample unit ordinaryPilotPruningBases
      extra auxiliaryPrime covered markCovered member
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
    (bases := ordinaryPilotPruningBases) (by norm_num [ordinaryPilotPruningBases_card])
  have extraCount : (extra.card : ℝ) ≤ z + 514 :=
    (show (extra.card : ℝ) ≤ (ordinaryPilotPruningBases ∪ extra).card from
      Nat.cast_le.mpr (card_le_card subset_union_right)).trans counted
  let correction : ℝ := 2 + (4 / 5) * length^2 + (z + 514) * (length / 4)
  have correctionNonnegative : 0 ≤ correction := by unfold correction; positivity
  have rateNonnegative : 0 ≤ centralLateAPMainRate N := by unfold centralLateAPMainRate centralSingletonEffective; positivity
  have spectralCap : centralLateAPRate N (ordinaryPilotPruningBases ∪ extra) ≤ centralLateAPMainRate N + correction := by
    have compare := mul_le_mul_of_nonneg_right counted (show 0 ≤ length / 4 by positivity)
    unfold correction centralLateAPRate centralLateAPCorrection
    change centralLateAPMainRate N + (2 + (4 / 5) * length^2 + _) ≤ _
    linarith only [compare]
  rw [key]
  refine price.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left spectralCap (by norm_num)) childNonneg)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right extraCount (by positivity)) (by positivity))).trans ?_)
  calc
    _ = (5 / 2 : ℝ) * centralLateAPMainRate N * sprintTailTerminalChildMass block.2.toFinset +
        (5 / 2 : ℝ) * correction * sprintTailTerminalChildMass block.2.toFinset +
        ((block.2.length : ℝ) + 1) * ((z + 514) * (length / 4)) := by ring
    _ ≤ (5 / 2 : ℝ) * centralLateAPMainRate N * sprintTailTerminalChildMass (tailLastPrimeChildren last) +
        (5 / 2 : ℝ) * correction * ((block.2.length : ℝ) + 1) +
        ((block.2.length : ℝ) + 1) * ((z + 514) * (length / 4)) := by
      gcongr
    _ = _ := by unfold tailDistributionSecondaryUnit correction z length; ring

#print axioms centralLate_eachBlock_bound

end
end UnifiedSievePilot

