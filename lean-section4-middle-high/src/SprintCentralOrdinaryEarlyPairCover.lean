import SprintCentralOrdinaryEarlyPairPrices

namespace UnifiedSievePilot

private theorem centralEarlyPairInterval_cover (cuts : List ℕ) {left p : ℕ}
    (above : left < p) (cutExists : ∃ cut ∈ cuts, p ≤ cut) :
    ∃ cell ∈ (left :: cuts).zip cuts, cell.1 < p ∧ p ≤ cell.2 := by
  induction cuts generalizing left with
  | nil => simpa using cutExists
  | cons cut tail inductionHypothesis =>
    by_cases before : p ≤ cut
    · exact ⟨(left, cut), by simp, above, before⟩
    · have existsTail : ∃ next ∈ tail, p ≤ next := by
        obtain ⟨next, member, bound⟩ := cutExists
        rcases List.mem_cons.mp member with rfl | inTail
        · exact (before bound).elim
        · exact ⟨next, inTail, bound⟩
      obtain ⟨cell, member, low, high⟩ := inductionHypothesis (lt_of_not_ge before) existsTail
      exact ⟨cell, by simpa only [List.zip_cons_cons, List.mem_cons] using Or.inr member, low, high⟩

theorem centralEarlyPairBlock_cover {lastPrime p : ℕ} (prime : p.Prime)
    (afterSmall : 2 < p) (afterLast : lastPrime < p) (old : p ≤ 4603) :
    ∃ cell ∈ centralEarlyPairIntervals lastPrime, p ∈ centralEarlyPairBlock cell.1 cell.2 := by
  let cuts := centralEarlyPairCuts.filter (lastPrime < ·)
  have finalCut : 4603 ∈ cuts := by
    have lastSmall : lastPrime < 4603 := afterLast.trans_le old
    simp [cuts, centralEarlyPairCuts, lastSmall]
  obtain ⟨cell, member, low, high⟩ := centralEarlyPairInterval_cover cuts afterLast ⟨4603, finalCut, old⟩
  exact ⟨cell, member, centralEarlyPairBlock_mem.mpr ⟨prime, afterSmall, low, high, old⟩⟩

#print axioms centralEarlyPairBlock_cover

end UnifiedSievePilot
