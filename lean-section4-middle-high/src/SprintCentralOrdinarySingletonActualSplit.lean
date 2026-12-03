import SprintCentralOrdinaryFiberStructure
import SprintTailDistributionSingletonPhysical

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- Separate the two singleton ranks from all other true entries at a fixed
last tested prime, retaining the one-half weight of marked entries. -/
theorem centralOrdinary_late_fiber_split_singleton {N last : ℕ}
    (sample : ℕ → ℝ) :
    ((tailDistributionPreviousFiber N 1 last sample).card : ℝ) +
        ((tailDistributionMarkedFiber N last sample).card : ℝ) / 2 =
      (((tailDistributionPreviousFiber N 1 last sample).filter (fun w => 3 ≤ w.length)).card : ℝ) +
        (((tailDistributionMarkedFiber N last sample).filter (fun entry => 2 ≤ entry.2.length)).card : ℝ) / 2 +
        (tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2 := by
  let roots := tailDistributionPreviousFiber N 1 last sample
  let marked := tailDistributionMarkedFiber N last sample
  have rootFilters : roots.filter (fun w => ¬w.length = 1) = roots.filter (fun w => 3 ≤ w.length) := by
    ext w
    simp only [mem_filter]
    constructor
    · rintro ⟨member, notSingleton⟩
      refine ⟨member, ?_⟩
      have parity : w.length % 2 = 1 :=
        (centralOrdinary_physicalFiber_structure member).2.2.2.1
      omega
    · rintro ⟨member, rank⟩
      exact ⟨member, by omega⟩
  have markFilters : marked.filter (fun entry => ¬entry.2 = []) =
      marked.filter (fun entry => 2 ≤ entry.2.length) := by
    ext entry
    rcases entry with ⟨mark, w⟩
    simp only [mem_filter]
    refine ⟨fun ⟨member, nonempty⟩ => ⟨member, ?_⟩, fun ⟨member, large⟩ => ⟨member, ?_⟩⟩
    · obtain ⟨markIn, wIn⟩ := tailDistributionMarkedFiber_mem.mp member
      have prime := (tail_distribution_lowMark_support markIn).1
      have parity := (centralOrdinary_physicalFiber_structure wIn).2.2.2.1
      rw [ite_eq_right prime.ne_one] at parity
      have nonzero : w.length ≠ 0 := fun zero => nonempty (List.length_eq_zero_iff.mp zero)
      omega
    · intro empty
      simp [empty] at large
  have rootParts := card_filter_add_card_filter_not (s := roots) (fun w => w.length = 1)
  have markParts := card_filter_add_card_filter_not (s := marked) (fun entry => entry.2 = [])
  rw [rootFilters] at rootParts
  rw [markFilters] at markParts
  have rootReal := congrArg (fun n : ℕ => (n : ℝ)) rootParts
  have markReal := congrArg (fun n : ℕ => (n : ℝ)) markParts
  push_cast at rootReal markReal
  change (((roots.filter (fun w => w.length = 1)).card : ℝ) +
    ((roots.filter (fun w => 3 ≤ w.length)).card : ℝ)) = (roots.card : ℝ) at rootReal
  change (((marked.filter (fun entry => entry.2 = [])).card : ℝ) +
    ((marked.filter (fun entry => 2 ≤ entry.2.length)).card : ℝ)) = (marked.card : ℝ) at markReal
  change (roots.card : ℝ) + (marked.card : ℝ) / 2 =
    ((roots.filter (fun w => 3 ≤ w.length)).card : ℝ) +
    ((marked.filter (fun entry => 2 ≤ entry.2.length)).card : ℝ) / 2 +
    ((roots.filter (fun w => w.length = 1)).card : ℝ) +
    ((marked.filter (fun entry => entry.2 = [])).card : ℝ) / 2
  linarith only [rootReal, markReal]

#print axioms centralOrdinary_late_fiber_split_singleton

end
end UnifiedSievePilot
