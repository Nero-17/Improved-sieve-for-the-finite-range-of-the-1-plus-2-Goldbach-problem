import SprintCentralOrdinaryPhysicalFibers
import SprintTailDistributionSingletonPhysical
import SprintTailDistributionUntestedPrice

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical BigOperators

noncomputable section

def centralSingletonCoordinates (length : ℝ) : Finset ℕ :=
  ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊

def centralSingletonMarkedLast (N mark : ℕ) (sample : ℕ → ℝ) : Finset ℕ :=
  (centralSingletonCoordinates (log (N : ℝ))).filter (fun last => [] ∈ tailDistributionPreviousFiber N mark last sample)

private theorem centralSingleton_single_word {word : List ℕ} (rank : word.length = 1) :
    word = [word.headD 0] := by
  cases word with
  | nil => simp at rank
  | cons head rest => cases rest <;> simp_all

theorem centralSingleton_root_count_le (N r : ℕ) (sample : ℕ → ℝ) :
    tailDistributionSingletonRootCount N r sample ≤ (centralSingletonCoordinates (log (N : ℝ))).card := by
  let candidates := (tailDistributionPreviousFiber N 1 r sample).filter (fun w => w.length = 1)
  let key (word : List ℕ) := word.headD 0
  have injective : Set.InjOn key (candidates : Set (List ℕ)) := by
    intro a ha b hb same
    exact (centralSingleton_single_word (mem_filter.mp ha).2).trans
      ((congrArg (fun p => [p]) same).trans (centralSingleton_single_word (mem_filter.mp hb).2).symm)
  have included : candidates.image key ⊆ centralSingletonCoordinates (log (N : ℝ)) := by
    intro p hp
    obtain ⟨word, inCandidates, rfl⟩ := mem_image.mp hp
    obtain ⟨actual, degree⟩ := mem_filter.mp inCandidates
    have inWord : key word ∈ word.toFinset := by
      apply List.mem_toFinset.mpr
      have identity : word = [key word] := centralSingleton_single_word degree
      exact identity.symm ▸ List.mem_singleton.mpr rfl
    have evidence := centralOrdinary_physicalFiber_structure actual
    exact (mem_filter.mp (evidence.2.2.1 inWord)).1
  have count := card_le_card included
  rw [card_image_of_injOn injective] at count
  exact count

theorem centralSingleton_marked_count_eq (N r : ℕ) (sample : ℕ → ℝ) :
    tailDistributionSingletonMarkCount N r sample =
      ((ordinaryPrunedLowMarkIndices N).filter (fun mark => [] ∈ tailDistributionPreviousFiber N mark r sample)).card := by
  let entries := (tailDistributionMarkedFiber N r sample).filter (fun entry => entry.2 = [])
  have injective : Set.InjOn Prod.fst (entries : Set (ℕ × List ℕ)) := by
    intro a ha b hb same
    exact Prod.ext same ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have same : entries.image Prod.fst =
      (ordinaryPrunedLowMarkIndices N).filter (fun mark => [] ∈ tailDistributionPreviousFiber N mark r sample) := by
    ext mark
    constructor
    · intro found
      obtain ⟨⟨q, word⟩, member, equal⟩ := mem_image.mp found
      change q = mark at equal
      have empty : word = [] := (mem_filter.mp member).2
      subst q
      subst word
      exact mem_filter.mpr (tailDistributionMarkedFiber_mem.mp (mem_filter.mp member).1)
    · intro found
      exact mem_image.mpr ⟨(mark, []), mem_filter.mpr
        ⟨tailDistributionMarkedFiber_mem.mpr (mem_filter.mp found), rfl⟩, rfl⟩
  rw [← same, card_image_of_injOn injective]
  rfl

theorem centralSingleton_root_mass_le (N : ℕ) (sample : ℕ → ℝ) :
    (∑ r ∈ centralSingletonCoordinates (log (N : ℝ)), (tailDistributionSingletonRootCount N r sample : ℝ) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤ exp (3 * (3 / 32) * log (N : ℝ)) := by
  let coordinates := centralSingletonCoordinates (log (N : ℝ))
  let z := exp ((3 / 32) * log (N : ℝ))
  have count : (coordinates.card : ℝ) ≤ z := tail_positiveSupport_card coordinates (exp_pos _).le
    (fun p hp => ⟨(mem_filter.mp hp).2.2.one_le,
      (Nat.le_floor_iff (exp_pos _).le).mp (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))⟩)
  have each (r : ℕ) (member : r ∈ coordinates) : sprintTailTerminalChildMass (tailLastPrimeChildren r) ≤ z := by
    have notChild : r ∉ tailLastPrimeChildren r := fun hp => (Nat.lt_irrefl r) (mem_range.mp (mem_filter.mp hp).1)
    have included : insert r (tailLastPrimeChildren r) ⊆ coordinates := by
      intro p hp
      rcases mem_insert.mp hp with rfl | child
      · exact member
      obtain ⟨before, lower, prime⟩ := mem_filter.mp child
      have cap := mem_range.mp (mem_filter.mp member).1
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp before).trans cap), by omega, prime⟩
    have bound := card_le_card included
    rw [card_insert_of_notMem notChild] at bound
    have boundReal : ((tailLastPrimeChildren r).card : ℝ) + 1 ≤ coordinates.card := by exact_mod_cast bound
    exact (sprintTailTerminal_childMass_le_card (children := tailLastPrimeChildren r) (fun p hp =>
      (show 3 ≤ 11 by norm_num).trans (mem_filter.mp hp).2.1)).trans (boundReal.trans count)
  have massNonnegative (r : ℕ) : 0 ≤ sprintTailTerminalChildMass (tailLastPrimeChildren r) := by
    unfold sprintTailTerminalChildMass
    apply add_nonneg (abs_nonneg _)
    apply sum_nonneg
    intro p hp
    have above : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
    unfold ordinaryPrimeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith only [above])).mpr (by linarith only [above]))
  have sums : (∑ r ∈ coordinates, (tailDistributionSingletonRootCount N r sample : ℝ) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤ (coordinates.card : ℝ) * z^2 := by
    calc
      _ ≤ ∑ r ∈ coordinates, z^2 := sum_le_sum (fun r hr =>
        (mul_le_mul ((Nat.cast_le.mpr (centralSingleton_root_count_le N r sample)).trans count)
          (each r hr) (massNonnegative r) (exp_pos _).le).trans_eq (by ring))
      _ = _ := by simp [nsmul_eq_mul]
  refine sums.trans ((mul_le_mul_of_nonneg_right count (sq_nonneg z)).trans_eq ?_)
  rw [show z * z^2 = z^3 by ring]
  unfold z
  rw [← exp_nat_mul]
  congr 1 <;> push_cast <;> ring

theorem centralSingleton_marked_mass_transpose (N : ℕ) (sample : ℕ → ℝ) :
    (∑ r ∈ centralSingletonCoordinates (log (N : ℝ)), (tailDistributionSingletonMarkCount N r sample : ℝ) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) =
      ∑ q ∈ ordinaryPrunedLowMarkIndices N, ∑ r ∈ centralSingletonMarkedLast N q sample,
        sprintTailTerminalChildMass (tailLastPrimeChildren r) := by
  let amount := fun r => sprintTailTerminalChildMass (tailLastPrimeChildren r)
  calc
    _ = ∑ r ∈ centralSingletonCoordinates (log (N : ℝ)), ∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        if [] ∈ tailDistributionPreviousFiber N mark r sample then amount r else 0 := by
      apply sum_congr rfl
      intro r _
      rw [centralSingleton_marked_count_eq, ← sum_filter, sum_const, nsmul_eq_mul]
    _ = ∑ mark ∈ ordinaryPrunedLowMarkIndices N, ∑ r ∈ centralSingletonCoordinates (log (N : ℝ)),
        if [] ∈ tailDistributionPreviousFiber N mark r sample then amount r else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro mark _
      rw [← sum_filter]
      rfl

#print axioms centralSingleton_root_mass_le
#print axioms centralSingleton_marked_mass_transpose

end
end UnifiedSievePilot
