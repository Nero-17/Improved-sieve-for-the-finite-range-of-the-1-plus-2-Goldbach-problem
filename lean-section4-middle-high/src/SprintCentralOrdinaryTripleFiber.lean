import SprintCentralOrdinaryFiberStructure
import SprintTailDistributionPhysicalTriples

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

private theorem centralOrdinary_word_two {word : List ℕ} (size : word.length = 2) :
    ∃ larger smaller, word = [larger, smaller] := by
  cases word with
  | nil => simp at size
  | cons larger rest =>
    cases rest with
    | nil => simp at size
    | cons smaller tail =>
      have empty : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at size
        omega
      exact ⟨larger, smaller, by rw [empty]⟩

/-- Every actual marked triple is counted among pairs of eligible
predecessors with its exact physical exterior-mark column. -/
theorem centralOrdinary_markedTriple_filter_of_columns {N last : ℕ} (sample : ℕ → ℝ)
    (condition : ℕ → Prop) [DecidablePred condition] :
    let length := log (N : ℝ)
    let predecessors := tailDistributionPredecessors length last
    let column (larger smaller : ℕ) := (ordinaryPrunedLowMarkIndices N).filter fun mark =>
      condition mark ∧ ordinaryRosserPasses .upper (ordinaryPhysicalLabel length sample)
        (ordinaryMarkedLevel length mark) [larger, smaller, last]
    (((tailDistributionMarkedTriples N last sample).filter (fun entry => condition entry.1)).card : ℝ) ≤
      ∑ larger ∈ predecessors, ∑ smaller ∈ predecessors.filter (· < larger),
        ((column larger smaller).card : ℝ) := by
  intro length predecessors column
  let triples := (tailDistributionMarkedTriples N last sample).filter (fun entry => condition entry.1)
  let target := predecessors.sigma fun larger =>
    (predecessors.filter (· < larger)).sigma fun smaller => column larger smaller
  let key (entry : ℕ × List ℕ) : Σ _ : ℕ, Σ _ : ℕ, ℕ :=
    ⟨entry.2.headD 0, ⟨entry.2.tail.headD 0, entry.1⟩⟩
  have two (entry : ℕ × List ℕ) (member : entry ∈ triples) : entry.2.length = 2 :=
    (mem_filter.mp (mem_filter.mp member).1).2
  have targetMember : triples.image key ⊆ target := by
    intro candidate present
    obtain ⟨⟨mark, word⟩, member, rfl⟩ := mem_image.mp present
    obtain ⟨larger, smaller, rfl⟩ := centralOrdinary_word_two (two _ member)
    obtain ⟨markMember, fiber⟩ := tailDistributionMarkedFiber_mem.mp
      (mem_filter.mp (mem_filter.mp member).1).1
    obtain ⟨_, physical, supported, _, children, actual⟩ := centralOrdinary_physicalFiber_structure fiber
    have largerMember := supported (show larger ∈ ([larger, smaller] : List ℕ).toFinset by simp)
    have smallerMember := supported (show smaller ∈ ([larger, smaller] : List ℕ).toFinset by simp)
    have order := (pairwise_sort (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊) (· ≥ ·)).sublist
      ((ordinaryPhysicalDivisors_iff_sublist _ _).mp physical)
    have different := (sort_nodup (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊) (· ≥ ·)).sublist
      ((ordinaryPhysicalDivisors_iff_sublist _ _).mp physical)
    have strict : smaller < larger := by
      have lePrime : smaller ≤ larger := (List.pairwise_cons.mp order).1 smaller (by simp)
      have nePrime : smaller ≠ larger := by simpa [eq_comm] using (List.nodup_cons.mp different).1
      exact lt_of_le_of_ne lePrime nePrime
    have markPrime := (tail_distribution_lowMark_support markMember).1
    have terminal : ([larger, smaller, last], children) ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (if mark = 1 then false else true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) [] := actual
    rw [if_neg markPrime.ne_one] at terminal
    have pass := (tail_rosserBlock_terminal_support _ terminal).2.2.1
    have ready := (rosserWordPasses_at_root .upper (ordinaryPhysicalLabel length sample)
      (ordinaryMarkedLevel length mark) [larger, smaller, last]).mp pass
    change (⟨larger, ⟨smaller, mark⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ target
    exact mem_sigma.mpr ⟨largerMember, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨smallerMember, strict⟩, mem_filter.mpr ⟨markMember, (mem_filter.mp member).2, ready⟩⟩⟩
  have injective : Set.InjOn key (triples : Set (ℕ × List ℕ)) := by
    rintro ⟨mark, first⟩ inFirst ⟨otherMark, second⟩ inSecond equal
    obtain ⟨largeFirst, smallFirst, rfl⟩ := centralOrdinary_word_two (two _ inFirst)
    obtain ⟨largeSecond, smallSecond, rfl⟩ := centralOrdinary_word_two (two _ inSecond)
    have firstEqual := congrArg (fun value : Σ _ : ℕ, Σ _ : ℕ, ℕ => value.1) equal
    have secondEqual := congrArg (fun value : Σ _ : ℕ, Σ _ : ℕ, ℕ => value.2.1) equal
    have markEqual := congrArg (fun value : Σ _ : ℕ, Σ _ : ℕ, ℕ => value.2.2) equal
    change largeFirst = largeSecond at firstEqual
    change smallFirst = smallSecond at secondEqual
    change mark = otherMark at markEqual
    rw [firstEqual, secondEqual, markEqual]
  have count := card_le_card targetMember
  rw [card_image_of_injOn injective] at count
  simpa only [target, triples, card_sigma, Nat.cast_sum] using
    (Nat.cast_le.mpr count : (triples.card : ℝ) ≤ target.card)

#print axioms centralOrdinary_markedTriple_filter_of_columns

end
end UnifiedSievePilot
