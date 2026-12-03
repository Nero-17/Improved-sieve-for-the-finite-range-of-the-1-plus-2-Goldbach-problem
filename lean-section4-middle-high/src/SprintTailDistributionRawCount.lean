import SprintTailDistributionPhysicalEntries
import SprintTailTerminalSupportCount

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The actual accepted word family at one draw, before the exact terminal
regrouping. -/
def tailDistributionAcceptedWords (N mark : ℕ) (sample : ℕ → ℝ) : Finset (List ℕ) :=
  (ordinaryPhysicalDivisors (log (N : ℝ))).filter
    (ordinaryRosserPasses (if mark = 1 then .lower else .upper)
      (fun p => ordinaryPhysicalLabel (log (N : ℝ)) sample p / log (N : ℝ))
      (ordinaryMarkedLevel (log (N : ℝ)) mark / log (N : ℝ)))

/-- The sum of the number of terms in the actual terminal blocks is at most
the number of distinct actual accepted raw words. -/
theorem tailDistributionAcceptedWords_blocks_card {N mark : ℕ} (positive : 0 < log (N : ℝ))
    (sample : ℕ → ℝ) :
    (∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
      ((block.2.length : ℝ) + 1)) ≤ (tailDistributionAcceptedWords N mark sample).card := by
  let parity := if mark = 1 then OrdinaryParity.lower else OrdinaryParity.upper
  have exactCount := tailRosserTerminalValue_eq_physicalFilter parity positive sample (fun _ => (1 : ℝ))
    (level := ordinaryMarkedLevel (log (N : ℝ)) mark)
  change tailRosserTerminalValue parity (log (N : ℝ)) (ordinaryMarkedLevel (log (N : ℝ)) mark) sample (fun _ => (1 : ℝ)) =
    ∑ _ ∈ tailDistributionAcceptedWords N mark sample, (1 : ℝ) at exactCount
  simp only [sum_const, nsmul_eq_mul, mul_one] at exactCount
  have value (block : List ℕ × List ℕ) : tailRosserBlockValue (fun _ => (1 : ℝ)) block =
      (block.2.length : ℝ) + 1 := by
    unfold tailRosserBlockValue
    simp [add_comm]
  have compare : (∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
      ((block.2.length : ℝ) + 1)) =
      ((tailDistributionPhysicalBlockList N mark sample).map (tailRosserBlockValue (fun _ => (1 : ℝ)))).sum := by
    calc
      _ = ∑ block ∈ (tailDistributionPhysicalBlockList N mark sample).toFinset,
          tailRosserBlockValue (fun _ => (1 : ℝ)) block := sum_congr rfl (fun block _ => (value block).symm)
      _ = _ := List.sum_toFinset _ (tailDistributionPhysicalBlockList_nodup N mark sample)
  rw [compare, ← exactCount]
  by_cases root : mark = 1
  · simp [tailDistributionPhysicalBlockList, tailRosserTerminalValue, parity, root] <;> positivity
  · simp [tailDistributionPhysicalBlockList, tailRosserTerminalValue, parity, root] <;> positivity

/-- A raw word cutoff follows directly from the block cutoffs, including
the untested words. This uses the exact block identity with a nonnegative
test valuation, so it preserves support without any alternate sieve. -/
theorem tailDistributionAcceptedWords_cutoff {N mark : ℕ} (positive : 0 < log (N : ℝ))
    (sample : ℕ → ℝ) {height : ℝ}
    (emptyCutoff : (mark : ℝ) ≤ height)
    (singleCutoff : mark = 1 → ∀ p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊,
      ((mark * p : ℕ) : ℝ) ≤ height)
    (baseCutoff : ∀ block ∈ tailDistributionPhysicalBlockList N mark sample,
      ((mark * block.1.prod : ℕ) : ℝ) ≤ height)
    (childCutoff : ∀ block ∈ tailDistributionPhysicalBlockList N mark sample, ∀ p ∈ block.2,
      ((mark * (block.1 ++ [p]).prod : ℕ) : ℝ) ≤ height) :
    ∀ word ∈ tailDistributionAcceptedWords N mark sample,
      ((mark * word.prod : ℕ) : ℝ) ≤ height := by
  let parity := if mark = 1 then OrdinaryParity.lower else OrdinaryParity.upper
  let value (word : List ℕ) : ℝ := if ((mark * word.prod : ℕ) : ℝ) ≤ height then 0 else 1
  have identity := tailRosserTerminalValue_eq_physicalFilter parity positive sample value
    (level := ordinaryMarkedLevel (log (N : ℝ)) mark)
  have nonnegative (word : List ℕ) : 0 ≤ value word := by unfold value; split <;> norm_num
  have blocks : ((tailDistributionPhysicalBlockList N mark sample).map (tailRosserBlockValue value)).sum = 0 := by
    have allZero (block : List ℕ × List ℕ) (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
        tailRosserBlockValue value block = 0 := by
      unfold tailRosserBlockValue
      have base : value block.1 = 0 := if_pos (baseCutoff block member)
      have children : (block.2.map fun p => value (block.1 ++ [p])).sum = 0 := by
        rw [show (block.2.map fun p => value (block.1 ++ [p])) = block.2.map (fun _ => (0 : ℝ)) from
          List.map_congr_left (fun p hp => if_pos (childCutoff block member p hp))]
        simp
      rw [base, children, zero_add]
    rw [show ((tailDistributionPhysicalBlockList N mark sample).map (tailRosserBlockValue value)) =
      (tailDistributionPhysicalBlockList N mark sample).map (fun _ => (0 : ℝ)) from List.map_congr_left allZero]
    simp
  have initial : value [] = 0 := by simpa [value] using emptyCutoff
  have exactZero : tailRosserTerminalValue parity (log (N : ℝ))
      (ordinaryMarkedLevel (log (N : ℝ)) mark) sample value = 0 := by
    by_cases root : mark = 1
    · have singles : (((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)).map
          fun p => value [p]).sum = 0 := by
        rw [show (((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)).map
          fun p => value [p]) = ((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)).map
            (fun _ => (0 : ℝ)) from List.map_congr_left (fun p hp => by
              have bound := singleCutoff root p ((mem_sort (fun (a b : ℕ) => a ≥ b)).mp hp)
              simp only [value, List.prod_cons, List.prod_nil, mul_one, if_pos bound])]
        simp
      simpa [tailRosserTerminalValue, parity, root, initial, singles, tailDistributionPhysicalBlockList, root] using blocks
    · simpa [tailRosserTerminalValue, parity, root, initial, tailDistributionPhysicalBlockList, root] using blocks
  have sumZero : (∑ word ∈ tailDistributionAcceptedWords N mark sample, value word) = 0 :=
    identity.symm.trans exactZero
  intro word member
  have oneWord := single_le_sum (f := value) (fun other _ => nonnegative other) member
  rw [sumZero] at oneWord
  by_contra bad
  have cannot : value word = 1 := if_neg bad
  rw [cannot] at oneWord
  norm_num at oneWord

#print axioms tailDistributionAcceptedWords_blocks_card
#print axioms tailDistributionAcceptedWords_cutoff

end
end UnifiedSievePilot
