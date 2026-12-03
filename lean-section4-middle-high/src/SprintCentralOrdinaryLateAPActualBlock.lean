import SprintCentralOrdinaryLateAPBody
import SprintCentralOrdinaryLateAPPhysicalBlock
import SprintTailDistributionActualBlockPrice

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 2000000 in
/-- Pointwise cost of one true terminal block in the canonical sieve. Both
the full optional-child coefficient and the auxiliary pruning charge are explicit. -/
theorem centralLate_actual_terminal_block_price [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (lower : 108 ≤ log (N : ℝ)) (even : Even N)
    (markPhysical : mark = 1 ∨ mark.Prime ∧ 7 < mark ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) (bases extra : Finset ℕ)
    (primeAuxiliary : ∀ p ∈ bases ∪ extra, p.Prime)
    (covered : ordinaryActiveHead N ∪ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ ⊆ bases ∪ extra)
    (coverMark : mark ≠ 1 → mark ∈ bases ∪ extra) {block : List ℕ × List ℕ}
    (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    ∃ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊, ∃ earlier,
      block.1 = earlier ++ [last] ∧
      sprintTailTerminalChildMass block.2.toFinset ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) ∧
      |tailRosserBlockValue (fun w => ordinaryWordSign w * ordinaryHeadAPError N (mark * w.prod) bases) block| ≤
        (5 / 2 : ℝ) * centralLateAPRate N (bases ∪ extra) *
          sprintTailTerminalChildMass block.2.toFinset +
          ((block.2.length : ℝ) + 1) * ((extra.card : ℝ) * (log (N : ℝ) / 4)) := by
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let physical := (coordinates.sort (· ≥ ·))
  let fixed := sprintTailTerminalFixedPrimes mark block.1
  let children := block.2.toFinset
  have markPositive : 0 < mark := by
    rcases markPhysical with root | marked
    · simp [root]
    · exact marked.1.pos
  have limitWitness : ∃ last ∈ coordinates, ∃ earlier, block.1 = earlier ++ [last] ∧
      ∀ child, child = 1 ∨ child ∈ block.2 →
        (((mark * block.1.prod * child : ℕ) : ℝ)) ≤ exp (centralSingletonEffective * log (N : ℝ) - 2.9) :=
    by simpa only [coordinates, centralSingletonCoordinates] using
      (centralLate_terminal_body lower markPositive sample unit member)
  obtain ⟨last, lastMember, earlier, split, bounded⟩ := limitWitness
  obtain ⟨_, support, _, _⟩ := tail_rosserBlock_terminal_support _ member
  have physicalSupport : (block.1 ++ block.2).Sublist physical := support
  have jointlyDistinct := (sort_nodup coordinates (· ≥ ·)).sublist physicalSupport
  have collectivelyOrdered := (pairwise_sort coordinates (· ≥ ·)).sublist physicalSupport
  obtain ⟨wordDistinct, childDistinct, apart⟩ := List.nodup_append.mp jointlyDistinct
  have inCoordinates (p : ℕ) (hp : p ∈ block.1 ++ block.2) : p ∈ coordinates :=
    (mem_sort (fun (a b : ℕ) => a ≥ b)).mp (physicalSupport.subset hp)
  have childBelow (p : ℕ) (present : p ∈ block.2) : p < last := by
    have endMember : last ∈ block.1 := by rw [split]; simp
    have order := (List.pairwise_append.mp collectivelyOrdered).2.2 last endMember p present
    exact lt_of_le_of_ne order (Ne.symm (apart last endMember p present))
  have sieveFacts {p : ℕ} (hp : p ∈ coordinates) : p.Prime ∧ 7 < p :=
    ⟨(mem_filter.mp hp).2.2, (mem_filter.mp hp).2.1⟩
  have cutoffFacts {p : ℕ} (hp : p ∈ coordinates) : (p : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
    exact (Nat.le_floor_iff (exp_pos _).le).mp (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
  have lastChildren : children ⊆ tailLastPrimeChildren last := by
    intro p pChild
    have present := List.mem_toFinset.mp pChild
    have facts := sieveFacts (inCoordinates p (List.mem_append_right _ present))
    have eleven : 11 ≤ p := by by_contra h; interval_cases p <;> norm_num at facts
    exact mem_filter.mpr ⟨mem_range.mpr (childBelow p present), eleven, facts.1⟩
  have markOutside : mark ∉ block.1 ++ block.2 := by
    intro hp
    have included := inCoordinates mark hp
    rcases markPhysical with root | marked
    · have above := (sieveFacts included).2
      omega
    · exact marked.2.2.not_ge (cutoffFacts included)
  have markOutsideWord : mark ∉ block.1 := fun hp => markOutside (List.mem_append_left _ hp)
  have childOutside (p : ℕ) (present : p ∈ block.2) : p ∉ fixed := by
    unfold fixed sprintTailTerminalFixedPrimes
    split
    · exact fun hp => apart p (List.mem_toFinset.mp hp) p present rfl
    · intro hp
      rcases mem_insert.mp hp with rfl | inWord
      · exact markOutside (List.mem_append_right _ present)
      · exact apart p (List.mem_toFinset.mp inWord) p present rfl
  have fixedCases (p : ℕ) (hp : p ∈ fixed) : p ∈ block.1 ∨ (p = mark ∧ mark ≠ 1) := by
    unfold fixed sprintTailTerminalFixedPrimes at hp
    split at hp
    · exact Or.inl (List.mem_toFinset.mp hp)
    · rcases mem_insert.mp hp with rfl | word
      · exact Or.inr ⟨rfl, by assumption⟩
      · exact Or.inl (List.mem_toFinset.mp word)
  have valid (p : ℕ) (hp : p ∈ fixed ∪ children) : p.Prime ∧ 7 < p := by
    rcases mem_union.mp hp with core | child
    · rcases fixedCases p core with word | ⟨rfl, notRoot⟩
      · exact sieveFacts (inCoordinates p (List.mem_append_left _ word))
      · exact ⟨(markPhysical.resolve_left notRoot).1, (markPhysical.resolve_left notRoot).2.1⟩
    · exact sieveFacts (inCoordinates p (List.mem_append_right _ (List.mem_toFinset.mp child)))
  have supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases ∪ extra := by
    intro p hp
    rcases mem_union.mp hp with head | blockSupport
    · exact covered (mem_union_left _ head)
    rcases mem_union.mp blockSupport with core | child
    · rcases fixedCases p core with word | ⟨rfl, notRoot⟩
      · exact covered (mem_union_right _ (inCoordinates p (List.mem_append_left _ word)))
      · exact coverMark notRoot
    · exact covered (mem_union_right _ (inCoordinates p (List.mem_append_right _ (List.mem_toFinset.mp child))))
  have logLevel (factors : Finset ℕ) (validFactors : ∀ p ∈ factors, p.Prime ∧ 7 < p)
      (raw : (modulus factors : ℝ) ≤ exp (centralSingletonEffective * log (N : ℝ) - 2.9)) :
      log (modulus factors : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9 :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr (prod_pos (fun p hp => (validFactors p hp).1.pos)))).mpr raw
  have fixedRaw : (modulus fixed : ℝ) ≤ exp (centralSingletonEffective * log (N : ℝ) - 2.9) := by
    rw [sprintTailTerminal_fixedModulus wordDistinct markOutsideWord]
    simpa using bounded 1 (Or.inl rfl)
  have childLevel (p : ℕ) (hp : p ∈ children) :
      log (modulus (insert p fixed) : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9 := by
    apply logLevel
    · intro q hq
      rcases mem_insert.mp hq with rfl | remaining
      · exact valid q (mem_union_right _ hp)
      · exact valid q (mem_union_left _ remaining)
    have noRepeat := childOutside p (List.mem_toFinset.mp hp)
    unfold modulus
    rw [prod_insert noRepeat]
    change ((p * modulus fixed : ℕ) : ℝ) ≤ _
    rw [sprintTailTerminal_fixedModulus wordDistinct markOutsideWord, mul_comm p]
    exact bounded p (Or.inr (List.mem_toFinset.mp hp))
  have fixedLevel := logLevel fixed (fun p hp => valid p (mem_union_left _ hp)) fixedRaw
  have blockBound := centralLate_AP_le lower even bases extra fixed children
    primeAuxiliary (disjoint_left.mpr fun p core child => childOutside p (List.mem_toFinset.mp child) core)
    valid supported fixedLevel childLevel
  have three (p : ℕ) (hp : p ∈ tailLastPrimeChildren last) : 3 ≤ p := by
    have large := (mem_filter.mp hp).2.1
    omega
  have weight := sprintTailTerminal_childMass_mono lastChildren three
  refine ⟨last, lastMember, earlier, split, weight, ?_⟩
  change |tailRosserBlockValue (fun w => ordinaryWordSign w * ordinaryHeadAPError N (mark * w.prod) bases)
    (block.1, block.2)| ≤ _
  rw [sprintTailTerminal_blockValue_eq_AP N mark bases block.1 block.2 wordDistinct childDistinct
    markOutsideWord childOutside, abs_mul]
  have sign : |ordinaryWordSign block.1| = (1 : ℝ) := by unfold ordinaryWordSign; split <;> norm_num
  rw [sign, one_mul]
  unfold children at blockBound
  rw [List.toFinset_card_of_nodup childDistinct] at blockBound
  exact blockBound

#print axioms centralLate_actual_terminal_block_price

end
end UnifiedSievePilot

