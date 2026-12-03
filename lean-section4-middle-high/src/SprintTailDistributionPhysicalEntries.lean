import SprintTailDistributionSignedIntegral
import SprintTailTerminalDistinct

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The list of terminal blocks of a canonical root or exterior marked column. -/
def tailDistributionPhysicalBlockList (N mark : ℕ) (sample : ℕ → ℝ) : List (List ℕ × List ℕ) :=
  tailRosserTerminalBlocks (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) sample)
    (ordinaryMarkedLevel (log (N : ℝ)) mark)) (if mark = 1 then false else true)
    ((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)) []

private theorem tail_nodup_from_mandatory {blocks : List (List ℕ × List ℕ)}
    (keys : (blocks.map Prod.fst).Nodup) : blocks.Nodup := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
    obtain ⟨head, tail⟩ := List.nodup_cons.mp keys
    exact List.nodup_cons.mpr ⟨fun duplicated => head (List.mem_map_of_mem duplicated), ih tail⟩

theorem tailDistributionPhysicalBlockList_nodup (N mark : ℕ) (sample : ℕ → ℝ) :
    (tailDistributionPhysicalBlockList N mark sample).Nodup := by
  unfold tailDistributionPhysicalBlockList
  exact tail_nodup_from_mandatory (tail_terminalWords_nodup _ (sort_nodup _ _))

theorem tail_distribution_lowMark_support {N mark : ℕ} (member : mark ∈ ordinaryPrunedLowMarkIndices N) :
    mark.Prime ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ exp ((21 / 80) * log (N : ℝ)) := by
  obtain ⟨source, below⟩ := mem_filter.mp member
  obtain ⟨_, prime, above, _⟩ := mem_filter.mp source
  exact ⟨prime, above, below⟩

/-- The concrete untested part of the canonical signed ordinary error. -/
def tailDistributionUntested (N : ℕ) (bases : Finset ℕ) : ℝ :=
  ordinaryHeadAPError N 1 bases -
    (∑ p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊, ordinaryHeadAPError N p bases) -
    (∑ q ∈ ordinaryPrunedLowMarkIndices N, ordinaryHeadAPError N q bases) / 2

def tailDistributionBlockError (N mark : ℕ) (bases : Finset ℕ)
    (block : List ℕ × List ℕ) : ℝ :=
  tailRosserBlockValue (fun word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases) block

/-- Signed ordinary AP error at one draw as the actual root terminal blocks
minus half the actual terminal blocks of all exterior low marked columns. -/
theorem tailDistributionPhysicalPoint_eq_entries (N : ℕ) (bases : Finset ℕ)
    (draw : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) :
    let sample := sieveSample (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) draw
    tailSignedRosserAPPoint N bases draw = tailDistributionUntested N bases +
      (∑ block ∈ (tailDistributionPhysicalBlockList N 1 sample).toFinset,
        tailDistributionBlockError N 1 bases block) -
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
          tailDistributionBlockError N mark bases block) / 2 := by
  dsimp only
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let sample := sieveSample coordinates draw
  have rootLevel : ordinaryMarkedLevel (log (N : ℝ)) 1 = ordinaryUnmarkedLevel (log (N : ℝ)) := by
    simp [ordinaryMarkedLevel]
  have rootPart :
      tailRosserTerminalValue .lower (log (N : ℝ)) (ordinaryUnmarkedLevel (log (N : ℝ))) sample
        (fun word => ordinaryWordSign word * ordinaryHeadAPError N (1 * word.prod) bases) =
      ordinaryHeadAPError N 1 bases - (∑ p ∈ coordinates, ordinaryHeadAPError N p bases) +
      ∑ block ∈ (tailDistributionPhysicalBlockList N 1 sample).toFinset,
        tailDistributionBlockError N 1 bases block := by
    unfold tailRosserTerminalValue
    rw [List.sum_toFinset _ (tailDistributionPhysicalBlockList_nodup N 1 sample)]
    have single : ((coordinates.sort (· ≥ ·)).map (fun p => -(ordinaryHeadAPError N p bases))).sum =
        -(∑ p ∈ coordinates, ordinaryHeadAPError N p bases) := by
      rw [← sum_neg_distrib, ← List.sum_toFinset _ (sort_nodup _ _)]
      simp
    simp [tailDistributionPhysicalBlockList, rootLevel, tailDistributionBlockError, ordinaryWordSign, coordinates, single]
    ring
  have markPart (mark : ℕ) (member : mark ∈ ordinaryPrunedLowMarkIndices N) :
      tailRosserTerminalValue .upper (log (N : ℝ)) (ordinaryMarkedLevel (log (N : ℝ)) mark) sample
        (fun word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases) =
      ordinaryHeadAPError N mark bases +
      ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
        tailDistributionBlockError N mark bases block := by
    have exterior := (tail_distribution_lowMark_support member).1.ne_one
    unfold tailRosserTerminalValue
    rw [List.sum_toFinset _ (tailDistributionPhysicalBlockList_nodup N mark sample)]
    simp [tailDistributionPhysicalBlockList, exterior, tailDistributionBlockError, ordinaryWordSign]
  unfold tailSignedRosserAPPoint tailDistributionUntested
  change tailRosserTerminalValue .lower (log (N : ℝ)) (ordinaryUnmarkedLevel (log (N : ℝ))) sample
      (fun word => ordinaryWordSign word * ordinaryHeadAPError N (1 * word.prod) bases) -
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N, tailRosserTerminalValue .upper (log (N : ℝ))
      (ordinaryMarkedLevel (log (N : ℝ)) mark) sample
      (fun word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases)) / 2 = _
  rw [rootPart, sum_congr rfl markPart, sum_add_distrib]
  ring

#print axioms tailDistributionPhysicalPoint_eq_entries

end
end UnifiedSievePilot
