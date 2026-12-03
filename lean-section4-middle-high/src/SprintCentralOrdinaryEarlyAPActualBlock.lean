import SprintCentralOrdinaryEarlyAPBody
import SprintCentralOrdinarySmallConductor
import SprintCentralOrdinaryEarlyAPPhysicalBlock
import SprintTailDistributionActualBlockPrice

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 2000000 in
/-- Pointwise cost of one true terminal block in the canonical sieve. Both
the full optional-child coefficient and the auxiliary pruning charge are explicit. -/
theorem centralEarly_actual_terminal_block_price [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (even : Even N)
    (markPhysical : mark = 1 ∨ mark.Prime ∧ 7 < mark ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) (bases extra : Finset ℕ)
    (primeAuxiliary : ∀ p ∈ bases ∪ extra, p.Prime)
    (covered : ordinaryActiveHead N ∪ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ ⊆ bases ∪ extra)
    (coverMark : mark ≠ 1 → mark ∈ bases ∪ extra) {block : List ℕ × List ℕ}
    (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    ∃ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊, ∃ earlier,
      block.1 = earlier ++ [last] ∧
      |tailRosserBlockValue (fun w => ordinaryWordSign w * ordinaryHeadAPError N (mark * w.prod) bases) block| ≤
        (5 / 2 : ℝ) * centralEarlyAPMainRate N * sprintTailTerminalChildMass (tailLastPrimeChildren last) +
          ((block.2.length : ℝ) + 1) *
            ((5 / 2) * centralLateAPCorrection N (bases ∪ extra) + (extra.card : ℝ) * (log (N : ℝ) / 4)) := by
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let physical := (coordinates.sort (· ≥ ·))
  let fixed := sprintTailTerminalFixedPrimes mark block.1
  let children := block.2.toFinset
  have markPositive : 0 < mark := by
    rcases markPhysical with root | marked
    · simp [root]
    · exact marked.1.pos
  obtain ⟨last, lastMember, earlier, split, fixedBound, blockBound, largeBound⟩ :=
    centralEarly_terminal_body lower upper markPositive sample unit member
  obtain ⟨_, support, _, parity⟩ := tail_rosserBlock_terminal_support _ member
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
  have atLeastEleven {p : ℕ} (prime : p.Prime) (above : 7 < p) : 11 ≤ p := by
    by_contra h
    interval_cases p <;> norm_num at prime
  have sieveLarge {p : ℕ} (hp : p ∈ coordinates) : p.Prime ∧ 11 ≤ p := by
    have ⟨prime, above⟩ := sieveFacts hp
    exact ⟨prime, atLeastEleven prime above⟩
  have valid (p : ℕ) (hp : p ∈ fixed ∪ children) : p.Prime ∧ 11 ≤ p := by
    rcases mem_union.mp hp with core | child
    · rcases fixedCases p core with word | ⟨rfl, notRoot⟩
      · exact sieveLarge (inCoordinates p (List.mem_append_left _ word))
      · have ⟨prime, above, _⟩ := markPhysical.resolve_left notRoot
        exact ⟨prime, atLeastEleven prime above⟩
    · exact sieveLarge (inCoordinates p (List.mem_append_right _ (List.mem_toFinset.mp child)))
  have supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases ∪ extra := by
    intro p hp
    rcases mem_union.mp hp with head | blockSupport
    · exact covered (mem_union_left _ head)
    rcases mem_union.mp blockSupport with core | child
    · rcases fixedCases p core with word | ⟨rfl, notRoot⟩
      · exact covered (mem_union_right _ (inCoordinates p (List.mem_append_left _ word)))
      · exact coverMark notRoot
    · exact covered (mem_union_right _ (inCoordinates p (List.mem_append_right _ (List.mem_toFinset.mp child))))
  let length := log (N : ℝ)
  let top := (centralEarlyTestedSlope : ℝ) * length
  let body := log (modulus fixed : ℝ)
  let full := tailLastPrimeChildren last
  have lastIn : last ∈ block.1 := by rw [split]; simp
  have lastFixed : last ∈ fixed := by
    unfold fixed sprintTailTerminalFixedPrimes
    split
    · exact List.mem_toFinset.mpr lastIn
    · exact mem_insert_of_mem (List.mem_toFinset.mpr lastIn)
  have lastFacts := sieveLarge (inCoordinates last (List.mem_append_left _ lastIn))
  have minFixed (p : ℕ) (hp : p ∈ fixed) := (valid p (mem_union_left _ hp))
  have minChild (p : ℕ) (hp : p ∈ children) := (valid p (mem_union_right _ hp))
  have count : 2 ≤ fixed.card := by
    unfold fixed sprintTailTerminalFixedPrimes
    by_cases root : mark = 1
    · rw [ite_eq_left root, List.toFinset_card_of_nodup wordDistinct]
      simp only [ite_eq_left root, Bool.false_eq_true, ↓reduceIte] at parity
      have nonempty : 0 < block.1.length := by simp [split]
      omega
    · rw [ite_eq_right root, card_insert_of_notMem (by simpa only [List.mem_toFinset] using markOutsideWord),
        List.toFinset_card_of_nodup wordDistinct]
      have nonempty : 0 < block.1.length := by simp [split]
      omega
  have fixedPositive : 0 < modulus fixed := prod_pos (fun p hp => (minFixed p hp).1.pos)
  have bodyLower : 1 ≤ body := by
    have divisor : last ∣ modulus fixed := dvd_prod_of_mem (fun p : ℕ => p) lastFixed
    have compare : (11 : ℝ) ≤ (modulus fixed : ℝ) := by
      exact_mod_cast lastFacts.2.trans (Nat.le_of_dvd fixedPositive divisor)
    have small : (1 : ℝ) ≤ log 11 := by
      have enclosure := (ordinaryRationalLog_sound (input := 11) (scale := 3) (by decide) 10).1
      have rational : (1 : ℚ) ≤ (ordinaryRationalLog 11 3 10).1 := by decide +kernel
      exact (show (1 : ℝ) ≤ (ordinaryRationalLog 11 3 10).1 by exact_mod_cast rational).trans enclosure
    exact small.trans (log_le_log (by norm_num) compare)
  have fixedLevel {height : ℝ}
      (bound : ((mark * block.1.prod : ℕ) : ℝ) ≤ exp height) : body ≤ height := by
    apply (log_le_iff_le_exp (Nat.cast_pos.mpr fixedPositive)).mpr
    rwa [sprintTailTerminal_fixedModulus wordDistinct markOutsideWord]
  have childLevel (p : ℕ) (hp : p ∈ children) {height : ℝ}
      (bound : ((mark * block.1.prod * p : ℕ) : ℝ) ≤ exp height) :
      log (modulus (insert p fixed) : ℝ) ≤ height := by
    have noRepeat := childOutside p (List.mem_toFinset.mp hp)
    have pos : 0 < modulus (insert p fixed) := by
      unfold modulus
      rw [prod_insert noRepeat]
      exact Nat.mul_pos (minChild p hp).1.pos fixedPositive
    apply (log_le_iff_le_exp (Nat.cast_pos.mpr pos)).mpr
    unfold modulus
    rw [prod_insert noRepeat]
    change ((p * modulus fixed : ℕ) : ℝ) ≤ _
    rwa [sprintTailTerminal_fixedModulus wordDistinct markOutsideWord, mul_comm p]
  have childEq (p : ℕ) (hp : p ∈ children) :
      log (modulus (insert p fixed) : ℝ) = body + log (p : ℝ) := by
    unfold body modulus
    rw [prod_insert (childOutside p (List.mem_toFinset.mp hp)), Nat.cast_mul]
    change log ((p : ℝ) * (modulus fixed : ℝ)) = log (modulus fixed : ℝ) + log (p : ℝ)
    rw [log_mul (Nat.cast_ne_zero.mpr (minChild p hp).1.ne_zero)
      (Nat.cast_ne_zero.mpr fixedPositive.ne'), add_comm]
  have fullLarge (p : ℕ) (hp : p ∈ full) := (mem_filter.mp hp).2.1
  have separate : Disjoint fixed children :=
    disjoint_left.mpr fun p core child => childOutside p (List.mem_toFinset.mp child) core
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have topLarge : 5 ≤ top := by
    unfold top length
    norm_num [centralEarlyTestedSlope]
    linarith only [lower]
  have price :
      |sprintTailTerminalAPError N bases fixed children| ≤
        (5 / 2 : ℝ) * centralEarlyAPMainRate N * sprintTailTerminalChildMass full +
          ((children.card : ℝ) + 1) *
            ((5 / 2) * centralLateAPCorrection N (bases ∪ extra) + (extra.card : ℝ) * (length / 4)) := by
    by_cases small : last ≤ 53
    · have conductor := centralOrdinary_smallLast_conductor lastFacts.1 lastFacts.2 small
      have bodyBound := fixedLevel fixedBound
      have bodyUpper := fixedLevel (by simpa only [mul_one] using blockBound 1 (Or.inl rfl))
      change body ≤ top - 2.9 at bodyUpper
      have childUpper (p : ℕ) (hp : p ∈ children) : body + log (p : ℝ) ≤ top := by
        rw [← childEq p hp]
        have actual := childLevel p hp (blockBound p (Or.inr (List.mem_toFinset.mp hp)))
        change log (modulus (insert p fixed) : ℝ) ≤ top - 2.9 at actual
        linarith only [actual]
      apply centralEarly_AP_le lower even bases extra fixed children full primeAuxiliary separate valid supported
        count lastChildren fullLarge body (fun p => log (p : ℝ)) bodyLower (by linarith only [bodyUpper]) le_rfl
        (fun p hp => log_nonneg (by exact_mod_cast (by have h := fullLarge p hp; omega : 1 ≤ p)))
        (fun p hp => (childEq p hp).le) childUpper
      have weighted := mul_le_mul_of_nonneg_right bodyBound conductor.1.le
      have bounded := mul_le_mul_of_nonneg_left conductor.2 (by norm_num : (0 : ℝ) ≤ 50 / 193)
      change body * sprintTailTerminalChildMass full ≤
        (top - (tailLastPrimeLabel last : ℝ) + log (last : ℝ)) * sprintTailTerminalChildMass full at weighted
      change (50 / 193 : ℝ) * (∑ p ∈ full, (1 - ordinaryPrimeDensity p) * log (p : ℝ)) ≤
        (50 / 193) * (sprintTailTerminalChildMass full * ((tailLastPrimeLabel last : ℝ) - 4 - log (last : ℝ))) at bounded
      have nonnegative : 0 ≤ sprintTailTerminalChildMass full := conductor.1.le
      unfold centralEarlyConductorDiscount
      change _ ≤ (0.600001 + (50 / 193) * (top + log 105 / 2) -
        4 * (50 / 193) - 0.6575) * sprintTailTerminalChildMass full
      nlinarith only [weighted, bounded, nonnegative]
    · have large : 59 ≤ last := by
        have prime := lastFacts.1
        by_contra h
        interval_cases last <;> norm_num at prime
      have actual := fixedLevel (by simpa only [mul_one] using largeBound large 1 (Or.inl rfl))
      have cappedChild (p : ℕ) (hp : p ∈ children) :
          log (modulus (insert p fixed) : ℝ) ≤ top - 4 + 0 := by
        simpa only [add_zero] using childLevel p hp (largeBound large p (Or.inr (List.mem_toFinset.mp hp)))
      have upperTop : top - 4 ≤ top := sub_le_self _ (by norm_num)
      have fullNonnegative : 0 ≤ sprintTailTerminalChildMass full := by
          unfold sprintTailTerminalChildMass
          apply add_nonneg (abs_nonneg _) (sum_nonneg fun p hp => ?_)
          have atLeast : (11 : ℝ) ≤ p := by exact_mod_cast fullLarge p hp
          unfold ordinaryPrimeDensity
          exact sub_nonneg.mpr ((div_le_one (by linarith only [atLeast])).mpr (by linarith only [atLeast]))
      have priceCap : (50 / 193 : ℝ) * (top - 4 + log 105 / 2) - 0.0575 ≤
          centralEarlyConductorDiscount (log (N : ℝ)) := by
        unfold centralEarlyConductorDiscount
        change _ ≤ 0.600001 + (50 / 193) * (top + log 105 / 2) - 4 * (50 / 193) - 0.6575
        linarith
      refine centralEarly_AP_le lower even bases extra fixed children full primeAuxiliary separate valid supported
        count lastChildren fullLarge (top - 4) (fun _ => 0) (by linarith only [topLarge])
        upperTop actual (fun _ _ => le_rfl) cappedChild (fun _ _ => by simpa only [add_zero] using upperTop) ?_
      simpa only [mul_zero, sum_const_zero, add_zero] using mul_le_mul_of_nonneg_right priceCap fullNonnegative
  refine ⟨last, lastMember, earlier, split, ?_⟩
  change |tailRosserBlockValue (fun w => ordinaryWordSign w * ordinaryHeadAPError N (mark * w.prod) bases)
    (block.1, block.2)| ≤ _
  rw [sprintTailTerminal_blockValue_eq_AP N mark bases block.1 block.2 wordDistinct childDistinct
    markOutsideWord childOutside, abs_mul]
  have sign : |ordinaryWordSign block.1| = (1 : ℝ) := by unfold ordinaryWordSign; split <;> norm_num
  rw [sign, one_mul]
  unfold children at price
  rw [List.toFinset_card_of_nodup childDistinct] at price
  exact price

#print axioms centralEarly_actual_terminal_block_price

end
end UnifiedSievePilot

