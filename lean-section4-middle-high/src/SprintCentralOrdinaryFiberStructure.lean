import SprintTailDistributionPhysicalFibers

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

theorem centralOrdinary_physicalFiber_structure {N mark last : ℕ} {sample : ℕ → ℝ}
    {word : List ℕ} (member : word ∈ tailDistributionPreviousFiber N mark last sample) :
    let length := log (N : ℝ)
    last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ ∧
    word ∈ ordinaryPhysicalDivisors length ∧
    word.toFinset ⊆ tailDistributionPredecessors length last ∧
    (if mark = 1 then word.length % 2 = 1 else word.length % 2 = 0) ∧
    ∃ children, (word ++ [last], children) ∈ tailDistributionPhysicalBlockList N mark sample := by
  intro length
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let physicalOrder := coordinates.sort (· ≥ ·)
  obtain ⟨block, inFiber, wordEq⟩ := mem_image.mp member
  obtain ⟨inBlocks, endAtLast⟩ := mem_filter.mp inFiber
  change block.1.dropLast = word at wordEq
  have split : block.1 = word ++ [last] := endAtLast.trans (congrArg (fun before => before ++ [last]) wordEq)
  have actual := List.mem_toFinset.mp inBlocks
  have raw : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (if mark = 1 then false else true) physicalOrder [] := actual
  obtain ⟨_, combined, _, lengthParity⟩ := tail_rosserBlock_terminal_support _ raw
  have wordSublist : block.1.Sublist physicalOrder := (List.sublist_append_left _ _).trans combined
  rw [split] at wordSublist lengthParity
  have earlierSublist : word.Sublist physicalOrder := (List.sublist_append_left _ _).trans wordSublist
  have wordOrder := (pairwise_sort coordinates (· ≥ ·)).sublist wordSublist
  have wordNodup := (sort_nodup coordinates (· ≥ ·)).sublist wordSublist
  have lastMember : last ∈ coordinates :=
    (mem_sort (fun (a b : ℕ) => a ≥ b)).mp (wordSublist.subset (by simp))
  have smaller : word.toFinset ⊆ tailDistributionPredecessors length last := by
    intro p present
    have inWord := List.mem_toFinset.mp present
    have inCoordinates : p ∈ coordinates :=
      (mem_sort (fun (a b : ℕ) => a ≥ b)).mp (earlierSublist.subset inWord)
    have ordering := (List.pairwise_append.mp wordOrder).2.2 p inWord last (by simp)
    have distinct := (List.nodup_append.mp wordNodup).2.2 p inWord last (by simp)
    exact mem_filter.mpr ⟨inCoordinates, lt_of_le_of_ne ordering (Ne.symm distinct)⟩
  refine ⟨lastMember, (ordinaryPhysicalDivisors_iff_sublist _ _).mpr earlierSublist, smaller, ?_, block.2, ?_⟩
  · by_cases root : mark = 1
    · simp only [if_pos root, List.length_append, List.length_cons, List.length_nil, zero_add,
        Bool.false_eq_true, ↓reduceIte] at lengthParity ⊢
      omega
    · simp only [if_neg root, List.length_append, List.length_cons, List.length_nil, zero_add, ↓reduceIte]
        at lengthParity ⊢
      omega
  · exact (Prod.ext split rfl : block = (word ++ [last], block.2)) ▸ actual

#print axioms centralOrdinary_physicalFiber_structure

end
end UnifiedSievePilot

