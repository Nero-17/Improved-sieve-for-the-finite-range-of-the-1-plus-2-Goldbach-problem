import SprintCentralOrdinaryEarlyPairCover
import SprintCentralOrdinaryEarlyFrozenRows

namespace UnifiedSievePilot

private theorem centralEarlyPairInterval_left_le (cuts : List ℕ) {base start : ℕ}
    (baseStart : base ≤ start) (afterBase : ∀ bound ∈ cuts, base ≤ bound) {cell : ℕ × ℕ}
    (member : cell ∈ (start :: cuts).zip cuts) : base ≤ cell.1 := by
  induction cuts generalizing start with
  | nil => simp at member
  | cons first rest recurse =>
    rw [List.zip_cons_cons, List.mem_cons] at member
    rcases member with same | later
    · subst cell
      exact baseStart
    · exact recurse (afterBase first (by simp))
        (fun bound present => afterBase bound (List.mem_cons_of_mem _ present)) later

private theorem centralEarlyPairInterval_ordered (cuts : List ℕ) {left : ℕ}
    (ordered : cuts.Pairwise (· ≤ ·)) :
    ((left :: cuts).zip cuts).Pairwise (fun earlier later => earlier.2 ≤ later.1) := by
  induction cuts generalizing left with
  | nil => simp
  | cons first rest recurse =>
    rw [List.zip_cons_cons, List.pairwise_cons]
    obtain ⟨before, tails⟩ := List.pairwise_cons.mp ordered
    exact ⟨fun item member => centralEarlyPairInterval_left_le rest le_rfl before member, recurse tails⟩

theorem centralEarlyPairIntervals_ordered (last : ℕ) :
    (centralEarlyPairIntervals last).Pairwise (fun earlier later => earlier.2 ≤ later.1) := by
  unfold centralEarlyPairIntervals
  exact centralEarlyPairInterval_ordered _
    ((show centralEarlyPairCuts.Pairwise (· ≤ ·) by decide).filter _)

private theorem centralEarlyPairBoxes_contains (cells : List (ℕ × ℕ))
    {first second : ℕ × ℕ} {p s : ℕ}
    (ordered : cells.Pairwise (fun earlier later => earlier.2 ≤ later.1))
    (firstIn : first ∈ cells) (secondIn : second ∈ cells)
    (firstMember : p ∈ centralEarlyPairBlock first.1 first.2)
    (secondMember : s ∈ centralEarlyPairBlock second.1 second.2)
    (increasing : p < s) : (first, second) ∈ centralEarlyPairBoxes cells := by
  induction cells with
  | nil => simp at firstIn
  | cons head rest recurse =>
    obtain ⟨headBefore, tailOrder⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp firstIn with firstEq | firstIn
    · subst first
      rcases List.mem_cons.mp secondIn with secondEq | secondIn
      · subst second
        simp [centralEarlyPairBoxes]
      · have rectangle : (head, second) ∈ rest.map (head, ·) :=
          List.mem_map.mpr ⟨second, secondIn, rfl⟩
        simp only [centralEarlyPairBoxes, List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl rectangle)
    · rcases List.mem_cons.mp secondIn with secondEq | secondIn
      · subst second
        have after := (centralEarlyPairBlock_mem.mp firstMember).2.2.1
        have before := (centralEarlyPairBlock_mem.mp secondMember).2.2.2.1
        exact False.elim ((not_lt_of_ge (before.trans (headBefore first firstIn)))
          (after.trans increasing))
      · have later := recurse tailOrder firstIn secondIn
        simp only [centralEarlyPairBoxes, List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr later)

/-- Every increasing pair of true old predecessors is covered by a diagonal
or an ordered rectangle of the frozen partition. -/
theorem centralEarlyPairBoxes_cover {last p s : ℕ}
    (primeP : p.Prime) (primeS : s.Prime) (lastLarge : 2 ≤ last)
    (above : last < p) (increasing : p < s) (old : s ≤ 4603) :
    ∃ box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals last),
      p ∈ centralEarlyPairBlock box.1.1 box.1.2 ∧ s ∈ centralEarlyPairBlock box.2.1 box.2.2 := by
  have pLarge : 2 < p := lastLarge.trans_lt above
  have sLarge : 2 < s := pLarge.trans increasing
  obtain ⟨first, firstIn, firstMember⟩ :=
    centralEarlyPairBlock_cover primeP pLarge above (increasing.le.trans old)
  obtain ⟨second, secondIn, secondMember⟩ :=
    centralEarlyPairBlock_cover primeS sLarge (above.trans increasing) old
  exact ⟨(first, second), centralEarlyPairBoxes_contains _ (centralEarlyPairIntervals_ordered last)
    firstIn secondIn firstMember secondMember increasing, firstMember, secondMember⟩

#print axioms centralEarlyPairBoxes_cover

end UnifiedSievePilot
