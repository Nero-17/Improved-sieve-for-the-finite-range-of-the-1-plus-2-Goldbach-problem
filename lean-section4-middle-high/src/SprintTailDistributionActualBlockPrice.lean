import SprintTailDistributionActualCutoff
import SprintTailDistributionLastPrimeData
import SprintTailTerminalRate
import SprintTailTerminalWord

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators

private theorem tail_nat_cast_word_prod (word : List ℕ) :
    ((word.prod : ℕ) : ℝ) = (word.map (fun p : ℕ => (p : ℝ))).prod := by
  induction word with
  | nil => simp
  | cons p rest ih => simp [ih]

private theorem tail_lastCharge_at_eleven :
    2 * log (11 : ℝ) ≤ (tailLastPrimeLabel 11 : ℝ) := by
  have power : (11 : ℝ) ≤ exp (5 / 2) := by
    have taylor := sum_le_exp_of_nonneg (x := (5 / 2 : ℝ)) (by norm_num) 7
    norm_num [sum_range_succ, Nat.factorial] at taylor
    linarith only [taylor]
  have logBound := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 11)).mpr power
  have charge : (5 : ℝ) ≤ (tailLastPrimeLabel 11 : ℝ) := by exact_mod_cast (show (5 : ℚ) ≤ tailLastPrimeLabel 11 by decide +kernel)
  linarith only [logBound, charge]

private theorem tail_lastCharge_eleven_exp {sample : ℕ → ℝ} (unit : 0 ≤ sample 11 ∧ sample 11 ≤ 1) :
    (11 : ℝ)^2 ≤ exp ((tailLastPrimeLabel 11 : ℝ) / (1 - sample 11 / ((11 : ℝ) - 1))) := by
  have denominator : 0 < 1 - sample 11 / (11 - 1 : ℝ) := by linarith only [unit.2]
  have denominatorUpper : 1 - sample 11 / (11 - 1 : ℝ) ≤ 1 := by linarith only [unit.1]
  have logarithmNonnegative : 0 ≤ 2 * log (11 : ℝ) := by positivity
  have price := (le_div_iff₀ denominator).mpr
    ((mul_le_of_le_one_right logarithmNonnegative denominatorUpper).trans tail_lastCharge_at_eleven)
  have exponent := exp_le_exp.mpr price
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 11)] at exponent

private theorem tail_modulus_withHead_le {N : ℕ} {factors : Finset ℕ}
    (primeAbove : ∀ p ∈ factors, 7 < p) :
    modulus (ordinaryActiveHead N ∪ factors) ≤ 105 * modulus factors := by
  have apart : Disjoint (ordinaryActiveHead N) factors := by
    apply disjoint_left.mpr
    intro p head present
    have classified := (mem_filter.mp head).1
    change p ∈ ({3,5,7} : Finset ℕ) at classified
    simp only [mem_insert, mem_singleton] at classified
    have above := primeAbove p present
    omega
  have smaller : modulus (ordinaryActiveHead N) ≤ 105 := by
    have divides := prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) (filter_subset _ ordinaryHeadPrimes :
      ordinaryActiveHead N ⊆ ordinaryHeadPrimes)
    apply Nat.le_of_dvd (by norm_num : 0 < 105)
    norm_num [ordinaryHeadPrimes] at divides
    exact divides
  unfold modulus at *
  rw [prod_union apart]
  exact Nat.mul_le_mul_right _ smaller

set_option maxHeartbeats 1500000 in
/-- The true sampled terminal blocks, including an optional final child,
always lie within the effective ordinary modulus and the fixed head. -/
theorem tail_actual_terminal_block_modulus [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (tail : 280 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) {block : List ℕ × List ℕ}
    (member : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) sample)
        (ordinaryMarkedLevel (log (N : ℝ)) mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)) []) :
    ∃ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊,
      ∃ earlier, block.1 = earlier ++ [last] ∧
        ∀ child : ℕ, 1 ≤ child → child ≤ last →
          (((mark * block.1.prod * child : ℕ) : ℝ)) ≤ exp (((19 / 40) / 0.9986) * log (N : ℝ)) := by
  obtain ⟨earlier, last, split, lastMember, charged, cubic⟩ :=
    tailRosserPhysicalBlock_actualCutoffs tail markPositive parity sample unit member
  obtain ⟨lastAbove, lastPrime⟩ := (mem_filter.mp lastMember).2
  have lastAtLeast : 11 ≤ last := by
    by_contra tooSmall
    interval_cases last <;> norm_num at lastPrime
  have lastPositive : (0 : ℝ) < last := Nat.cast_pos.mpr lastPrime.pos
  have lastReal : (1 : ℝ) ≤ last := by exact_mod_cast (show 1 ≤ last by omega)
  have earlierNonneg : 0 ≤ (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod := by
    rw [← tail_nat_cast_word_prod]
    positivity
  have squareBound : (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod * (last : ℝ)^2 ≤
      exp (((19 / 40) / 0.9986) * log (N : ℝ)) := by
    by_cases larger : 13 ≤ last
    · exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr lastReal) (sq_nonneg (last : ℝ))] :
        (last : ℝ)^2 ≤ (last : ℝ)^3) earlierNonneg).trans (cubic larger).le
    · have eleven : last = 11 := by
        have notTwelve : last ≠ 12 := by rintro rfl; norm_num at lastPrime
        omega
      rw [eleven, ← tail_lastPrimeLabel_real, exp_sub] at charged
      have denominator := tail_lastCharge_eleven_exp (unit 11)
      rw [eleven]
      exact (mul_le_mul_of_nonneg_left denominator earlierNonneg).trans
        (le_of_lt ((lt_div_iff₀ (exp_pos _)).mp charged))
  refine ⟨last, lastMember, earlier, split, ?_⟩
  intro child childPositive childUpper
  have childReal : (child : ℝ) ≤ last := by exact_mod_cast childUpper
  have wordProduct : block.1.prod = earlier.prod * last := by simp [split, List.prod_append]
  rw [wordProduct]
  push_cast
  calc
    _ = (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod * (last : ℝ) * child := by ring
    _ ≤ (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod * (last : ℝ) * last :=
      mul_le_mul_of_nonneg_left childReal (mul_nonneg earlierNonneg lastPositive.le)
    _ = (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod * (last : ℝ)^2 := by ring
    _ ≤ _ := squareBound

#print axioms tail_actual_terminal_block_modulus

set_option maxHeartbeats 2000000 in
/-- Pointwise cost of one true terminal block in the canonical sieve. Both
the full optional-child coefficient and the auxiliary pruning charge are explicit. -/
theorem tail_actual_terminal_block_price [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (tail : 280 ≤ log (N : ℝ)) (even : Even N)
    (markPhysical : mark = 1 ∨ mark.Prime ∧ 7 < mark ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) (bases extra : Finset ℕ)
    (primeAuxiliary : ∀ p ∈ bases ∪ extra, p.Prime)
    (covered : ordinaryActiveHead N ∪ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ ⊆ bases ∪ extra)
    (coverMark : mark ≠ 1 → mark ∈ bases ∪ extra) {block : List ℕ × List ℕ}
    (member : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) sample)
        (ordinaryMarkedLevel (log (N : ℝ)) mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)) []) :
    ∃ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊, ∃ earlier,
      block.1 = earlier ++ [last] ∧
      sprintTailTerminalChildMass block.2.toFinset ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) ∧
      |tailRosserBlockValue (fun w => ordinaryWordSign w * ordinaryHeadAPError N (mark * w.prod) bases) block| ≤
        (5 / 2 : ℝ) * sprintTailTerminalCharacterPrice N (bases ∪ extra)
          (((19 / 40) / 0.9986) * log (N : ℝ) + log 105) *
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
      ∀ child : ℕ, 1 ≤ child → child ≤ last →
        (((mark * block.1.prod * child : ℕ) : ℝ)) ≤ exp (((19 / 40) / 0.9986) * log (N : ℝ)) := by
    cases parity
    · exact tail_actual_terminal_block_modulus tail markPositive .lower sample unit member
    · exact tail_actual_terminal_block_modulus tail markPositive .upper sample unit member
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
      (raw : (modulus factors : ℝ) ≤ exp (((19 / 40) / 0.9986) * log (N : ℝ))) :
      log (modulus (ordinaryActiveHead N ∪ factors) : ℝ) ≤ ((19 / 40) / 0.9986) * log (N : ℝ) + log 105 := by
    have headCap := tail_modulus_withHead_le (fun p hp => (validFactors p hp).2) (N := N)
    have realCap : (modulus (ordinaryActiveHead N ∪ factors) : ℝ) ≤ 105 * modulus factors := by exact_mod_cast headCap
    have rawCap := realCap.trans (mul_le_mul_of_nonneg_left raw (by norm_num : (0 : ℝ) ≤ 105))
    have nonzero : 0 < modulus (ordinaryActiveHead N ∪ factors) := by
      unfold modulus
      apply prod_pos
      intro p hp
      rcases mem_union.mp hp with head | witness
      · have side := (mem_filter.mp head).1
        change p ∈ ({3,5,7} : Finset ℕ) at side
        simp only [mem_insert, mem_singleton] at side
        omega
      · exact (validFactors p witness).1.pos
    have result := log_le_log (Nat.cast_pos.mpr nonzero) rawCap
    rwa [log_mul (by norm_num) (exp_pos _).ne', log_exp, add_comm] at result
  have fixedRaw : (modulus fixed : ℝ) ≤ exp (((19 / 40) / 0.9986) * log (N : ℝ)) := by
    rw [sprintTailTerminal_fixedModulus wordDistinct markOutsideWord]
    simpa using bounded 1 (by decide) (by
      have large := (sieveFacts lastMember).2
      omega)
  have childLevel (p : ℕ) (hp : p ∈ children) :
      log (modulus (ordinaryActiveHead N ∪ insert p fixed) : ℝ) ≤ ((19 / 40) / 0.9986) * log (N : ℝ) + log 105 := by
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
    exact bounded p (by have facts := valid p (mem_union_right _ hp); omega)
      (childBelow p (List.mem_toFinset.mp hp)).le
  have fixedLevel := logLevel fixed (fun p hp => valid p (mem_union_left _ hp)) fixedRaw
  have maximum : ((19 / 40) / 0.9986) * log (N : ℝ) + log 105 ≤ (3 / 5) * log (N : ℝ) := by
    have logCap : log (105 : ℝ) ≤ 5 := by
      have taylor := sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 8
      norm_num [sum_range_succ, Nat.factorial] at taylor
      exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 105)).mpr (by linarith only [taylor])
    linarith only [tail, logCap]
  have blockBound := sprintTailTerminal_AP_le_GRH (by linarith only [tail]) even bases extra fixed children
    primeAuxiliary (disjoint_left.mpr fun p core child => childOutside p (List.mem_toFinset.mp child) core)
    valid supported fixedLevel childLevel maximum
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

#print axioms tail_actual_terminal_block_price

end UnifiedSievePilot
