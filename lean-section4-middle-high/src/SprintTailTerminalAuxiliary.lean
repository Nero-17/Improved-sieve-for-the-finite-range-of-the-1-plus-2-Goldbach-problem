import SprintTailOrdinarySquareGeometry
import SprintOrdinaryAPHead

namespace UnifiedSievePilot

open Finset

noncomputable section

/-- The shared auxiliary pruning contains every prime up to the tail cutoff
and, in a marked column, the exterior prime. -/
def sprintTailTerminalAuxiliary (cutoff : ℝ) (mark : ℕ) : Finset ℕ :=
  if mark.Prime then insert mark (sprintTailOrdinarySquarePruning cutoff)
  else sprintTailOrdinarySquarePruning cutoff

theorem sprintTailTerminalAuxiliary_prime {cutoff : ℝ} {mark p : ℕ}
    (member : p ∈ sprintTailTerminalAuxiliary cutoff mark) : p.Prime := by
  unfold sprintTailTerminalAuxiliary at member
  split at member
  · rename_i prime
    rcases mem_insert.mp member with rfl | inner
    · exact prime
    · exact (mem_filter.mp inner).2
  · exact (mem_filter.mp member).2

theorem sprintTailTerminalAuxiliary_mem {cutoff : ℝ} {mark p : ℕ}
    (prime : p.Prime) (inside : (p : ℝ) ≤ cutoff ∨ p = mark) :
    p ∈ sprintTailTerminalAuxiliary cutoff mark := by
  rcases inside with below | rfl
  · have floor : p ≤ ⌊cutoff⌋₊ :=
      (Nat.le_floor_iff ((Nat.cast_nonneg p).trans below)).mpr below
    have membership : p ∈ sprintTailOrdinarySquarePruning cutoff :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le floor), prime⟩
    unfold sprintTailTerminalAuxiliary
    split
    · exact mem_insert_of_mem membership
    · exact membership
  · simp [sprintTailTerminalAuxiliary, prime]

theorem sprintTailTerminalAuxiliary_support {N mark : ℕ} {cutoff : ℝ}
    (cutoffLarge : 7 ≤ cutoff) {fixed children : Finset ℕ}
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ ((p : ℝ) ≤ cutoff ∨ p = mark)) :
    ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ sprintTailTerminalAuxiliary cutoff mark := by
  intro p member
  rcases mem_union.mp member with head | tail
  · have facts := (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp head).1
    exact sprintTailTerminalAuxiliary_mem facts.2.2
      (Or.inl ((show (p : ℝ) ≤ 7 by exact_mod_cast facts.2.1).trans cutoffLarge))
  · exact sprintTailTerminalAuxiliary_mem (valid p tail).1 (valid p tail).2

theorem sprintTailTerminalAuxiliary_card {cutoff : ℝ} (cutoffNN : 0 ≤ cutoff) (mark : ℕ) :
    ((sprintTailTerminalAuxiliary cutoff mark).card : ℝ) ≤ cutoff + 2 := by
  have start := sprintTailOrdinarySquarePruning_card cutoffNN
  unfold sprintTailTerminalAuxiliary
  split
  · have step : ((insert mark (sprintTailOrdinarySquarePruning cutoff)).card : ℝ) ≤
        (sprintTailOrdinarySquarePruning cutoff).card + 1 := by exact_mod_cast card_insert_le _ _
    linarith only [start, step]
  · linarith only [start]

theorem sprintTailTerminalAuxiliary_union_card {cutoff : ℝ} (cutoffNN : 0 ≤ cutoff)
    (mark : ℕ) {bases : Finset ℕ} (basesLimit : bases.card ≤ 512) :
    ((bases ∪ sprintTailTerminalAuxiliary cutoff mark).card : ℝ) ≤ cutoff + 514 := by
  have union : ((bases ∪ sprintTailTerminalAuxiliary cutoff mark).card : ℝ) ≤
      (bases.card : ℝ) + (sprintTailTerminalAuxiliary cutoff mark).card := by
    exact_mod_cast card_union_le _ _
  have base : (bases.card : ℝ) ≤ 512 := by exact_mod_cast basesLimit
  linarith only [union, base, sprintTailTerminalAuxiliary_card cutoffNN mark]

#print axioms sprintTailTerminalAuxiliary_support
#print axioms sprintTailTerminalAuxiliary_union_card

end

end UnifiedSievePilot
