import SprintTailDistributionBlocks
import Mathlib.Tactic

namespace UnifiedSievePilot

/-- Every regrouped block has a nonempty passing word ending in a tested
letter, followed only by smaller optional children from the original list. -/
theorem tail_rosserBlock_terminal_support {α : Type*} (passes : List α → α → Bool)
    {nextTested : Bool} {primes selected : List α} {block : List α × List α}
    (member : block ∈ tailRosserTerminalBlocks passes nextTested primes selected) :
    block.1 ≠ [] ∧ (block.1 ++ block.2).Sublist primes ∧
      rosserWordPasses passes nextTested selected block.1 ∧
      block.1.length % 2 = (if nextTested then 1 else 0) := by
  induction primes generalizing nextTested selected block with
  | nil => simp [tailRosserTerminalBlocks] at member
  | cons p rest ih =>
    cases nextTested with
    | false =>
      simp only [tailRosserTerminalBlocks, List.mem_append] at member
      rcases member with skipped | included
      · obtain ⟨nonempty, sublist, wordPasses, parity⟩ := ih skipped
        exact ⟨nonempty, List.Sublist.cons _ sublist, wordPasses, parity⟩
      · obtain ⟨previous, previousMember, rfl⟩ := List.mem_map.mp included
        obtain ⟨_, sublist, wordPasses, parity⟩ := ih previousMember
        refine ⟨List.cons_ne_nil _ _, List.Sublist.cons_cons _ sublist, ?_, ?_⟩
        · simpa [rosserWordPasses] using wordPasses
        · simp at parity ⊢
          omega
    | true =>
      simp only [tailRosserTerminalBlocks, List.mem_append] at member
      rcases member with skipped | included
      · obtain ⟨nonempty, sublist, wordPasses, parity⟩ := ih skipped
        exact ⟨nonempty, List.Sublist.cons _ sublist, wordPasses, parity⟩
      · cases allowed : passes selected p with
        | false => simp [allowed] at included
        | true =>
          simp only [allowed, ↓reduceIte, List.mem_cons] at included
          rcases included with rfl | included
          · simp [rosserWordPasses, allowed]
          · obtain ⟨previous, previousMember, rfl⟩ := List.mem_map.mp included
            obtain ⟨_, sublist, wordPasses, parity⟩ := ih previousMember
            refine ⟨List.cons_ne_nil _ _, List.Sublist.cons_cons _ sublist, ?_, ?_⟩
            · simpa [rosserWordPasses, allowed] using wordPasses
            · simp at parity ⊢
              omega

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_rosserBlock_terminal_support
