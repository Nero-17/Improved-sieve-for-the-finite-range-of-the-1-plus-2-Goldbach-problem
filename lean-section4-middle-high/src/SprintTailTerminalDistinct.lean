import SprintTailTerminalSupportCount
import SprintTailDistributionBlockSupport

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

private theorem tail_terminalWords_member {α : Type*} (passes : List α → α → Bool)
    {upper : Bool} {prime selected word : List α}
    (member : word ∈ (tailRosserTerminalBlocks passes upper prime selected).map Prod.fst) :
    word ≠ [] ∧ word.Sublist prime := by
  obtain ⟨block, blockIn, rfl⟩ := List.mem_map.mp member
  obtain ⟨nonempty, sublist, _, _⟩ := tail_rosserBlock_terminal_support passes blockIn
  exact ⟨nonempty, (List.sublist_append_left ..).trans sublist⟩

/-- Each accepted terminal block has a different mandatory tested word.
Fixing its last prime therefore lets the preceding word serve as its key. -/
theorem tail_terminalWords_nodup {α : Type*} (passes : List α → α → Bool)
    {upper : Bool} {primes selected : List α} (distinct : primes.Nodup) :
    ((tailRosserTerminalBlocks passes upper primes selected).map Prod.fst).Nodup := by
  induction primes generalizing upper selected with
  | nil => simp [tailRosserTerminalBlocks]
  | cons p rest ih =>
    obtain ⟨outside, restDistinct⟩ := List.nodup_cons.mp distinct
    let skip (upper : Bool) := (tailRosserTerminalBlocks passes upper rest selected).map Prod.fst
    let take (upper : Bool) := (tailRosserTerminalBlocks passes upper rest (p :: selected)).map Prod.fst
    have skipped (b : Bool) : (skip b).Nodup := ih restDistinct
    have taken (b : Bool) : ((take b).map (List.cons p)).Nodup :=
      (ih restDistinct).map (fun _ _ equal => (List.cons.inj equal).2)
    have separated (first second : Bool) :
        (skip first).Disjoint ((take second).map (List.cons p)) := by
      intro w inSkip inTake
      obtain ⟨last, _, rfl⟩ := List.mem_map.mp inTake
      have sublist := (tail_terminalWords_member passes inSkip).2
      exact outside (sublist.subset (by simp))
    have singletonSeparate (upper : Bool) : [p] ∉ (take upper).map (List.cons p) := by
      intro joined
      obtain ⟨word, wordIn, equality⟩ := List.mem_map.mp joined
      exact (tail_terminalWords_member passes wordIn).1 (List.cons.inj equality).2
    have singletonSkipped (upper : Bool) : [p] ∉ skip upper := by
      intro joined
      exact outside ((tail_terminalWords_member passes joined).2.subset (by simp))
    have prepend (upper : Bool) :
        ((tailRosserTerminalBlocks passes upper rest (p :: selected)).map
          (fun block => (p :: block.1, block.2))).map Prod.fst =
          (take upper).map (List.cons p) := by
      simp only [take, List.map_map, Function.comp_def]
    cases upper with
    | false =>
      simp only [tailRosserTerminalBlocks, List.map_append, prepend]
      exact List.nodup_append.mpr ⟨skipped false, taken true, fun _ first _ second equal =>
        separated false true first (equal.symm ▸ second)⟩
    | true =>
      by_cases admitted : passes selected p = true
      · simp only [tailRosserTerminalBlocks, admitted, ↓reduceIte, List.map_append, List.map_cons, prepend]
        apply List.nodup_append.mpr
        refine ⟨skipped true, List.nodup_cons.mpr ⟨singletonSeparate false, taken false⟩, ?_⟩
        intro first inSkip second inTake same
        subst second
        rcases List.mem_cons.mp inTake with rfl | accepted
        · exact singletonSkipped true inSkip
        · exact separated true false inSkip accepted
      · have rejected : passes selected p = false := Bool.eq_false_of_not_eq_true admitted
        simp only [tailRosserTerminalBlocks, rejected, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact skipped true

/-- On any fixed-last-prime slice, dropping the last prime preserves the
cardinality. The generic marked product count applies to this earlier word. -/
theorem tail_terminal_precedingWord_card {r : ℕ} (entries : Finset (ℕ × List ℕ))
    (last : ∀ entry ∈ entries, ∃ earlier, entry.2 = earlier ++ [r]) :
    (entries.image (fun entry => (entry.1, entry.2.dropLast))).card = entries.card := by
  apply card_image_of_injOn
  intro x xMem y yMem equal
  obtain ⟨xPrefix, xWord⟩ := last x xMem
  obtain ⟨yPrefix, yWord⟩ := last y yMem
  have sameMark := congrArg Prod.fst equal
  have samePrefix := congrArg Prod.snd equal
  change x.2.dropLast = y.2.dropLast at samePrefix
  rw [xWord, yWord, List.dropLast_append_cons, List.dropLast_append_cons] at samePrefix
  simp only [List.dropLast_singleton, List.append_nil] at samePrefix
  exact Prod.ext sameMark (by rw [xWord, yWord, samePrefix])

#print axioms tail_terminalWords_nodup
#print axioms tail_terminal_precedingWord_card

end UnifiedSievePilot
