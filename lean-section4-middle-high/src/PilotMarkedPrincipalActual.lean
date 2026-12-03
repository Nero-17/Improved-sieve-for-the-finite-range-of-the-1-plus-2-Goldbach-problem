import PilotMarkedAdmittedPrincipal
import OrdinaryPhysicalWordSum

namespace UnifiedSievePilot

open MeasureTheory
open scoped Classical

noncomputable section

theorem pilotMarkedPhysicalWords {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ)) (word : List ℕ) :
    let length := Real.log (number : ℝ)
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    word ∈ ordinaryPhysicalDivisors length ↔ word.Sublist (rootPrimes cap).reverse := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))
  let cap := ordinaryPilotRootCap cutoff
  have bounds := ordinaryPilot_primeCutoff left right
  have not79 : cutoff ≠ 79 := ordinaryPrimeCutoff_ne_prime positive (by decide : Nat.Prime 79)
  have supportEq : ordinaryPrimePrefix ⌊cutoff⌋₊ = ordinaryPrimePrefix cap := by
    rw [ordinaryPilot_realPrefix bounds.1 bounds.2]
    unfold cap ordinaryPilotRootCap
    by_cases small : cutoff < 79
    · rw [ite_eq_left small, ite_eq_left small.le]
    · have large : ¬ cutoff ≤ 79 := fun bounded => not79 (le_antisymm bounded (le_of_not_gt small))
      rw [ite_eq_right small, ite_eq_right large]
  have sorted : (ordinaryPrimePrefix cap).sort (· ≥ ·) = (rootPrimes cap).reverse := by
    rw [← rootPrimes_toFinset_eq_ordinaryPrimePrefix]
    have regime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
    have ordered : ((rootPrimes cap).reverse).Pairwise (· ≥ ·) := by
      rcases regime with same | same
      · rw [same, pilotRootPrimes73]; decide +kernel
      · rw [same, pilotRootPrimes79]; decide +kernel
    have distinct : ((rootPrimes cap).reverse).Nodup := by
      rw [List.nodup_reverse]
      exact List.Nodup.filter _ List.nodup_range
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ larger smaller => le_antisymm smaller larger)
      (Finset.pairwise_sort _ _) ordered
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) distinct
    simp
  have allWords := ordinaryPhysicalDivisors_iff_sublist (Real.log (number : ℝ)) word
  dsimp only at allWords
  rw [allWords]
  change word.Sublist ((ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)) ↔
    word.Sublist (rootPrimes cap).reverse
  rw [supportEq, sorted]

private theorem markedLevel_strict_grid {length : ℝ} (positive : 0 < length) {mark : ℕ}
    (above : Real.exp ((3 / 32 : ℝ) * length) < (mark : ℝ)) :
    (markedLabelScale : ℝ) * (ordinaryMarkedLevel length mark / length) < 3812500000 := by
  have primePositive : (0 : ℝ) < mark := (Real.exp_pos _).trans above
  have logarithm := (Real.lt_log_iff_exp_lt primePositive).mpr above
  have logRatio : (3 / 32 : ℝ) < Real.log (mark : ℝ) / length :=
    (lt_div_iff₀ positive).mpr logarithm
  have normalized :
      ordinaryMarkedLevel length mark / length = (19 / 40 : ℝ) - Real.log (mark : ℝ) / length := by
    unfold ordinaryMarkedLevel ordinaryUnmarkedLevel
    rw [sub_div, mul_div_cancel_right₀ _ positive.ne']
  rw [normalized]
  norm_num [markedLabelScale]
  linarith

theorem pilotMarkedPhysicalWord_kept {length level : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (positive : 0 < level) (strictCap : (markedLabelScale : ℝ) * level < 3812500000)
    (possible certain : ℕ) (rightGate : (markedLabelScale : ℝ) * level ≤ possible)
    (sample : ℕ → ℝ) (unit : ∀ prime, 0 ≤ sample prime ∧ sample prime ≤ 1)
    (word : List ℕ)
    (sublist : word.Sublist (rootPrimes
      (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).reverse)
    (passes : ordinaryRosserPasses .upper (fun p => ordinaryPhysicalLabel length sample p / length) level word) :
    word ∈ markedSampleDivisors (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))) possible certain := by
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let initial := markedStartingState (rootPrimeProduct (rootPrimes cap))
  have sourceSublist : word.Sublist ((markedRootNodes cap).map MarkedScanNode.prime) := by
    rw [markedRootNodes_primes]
    exact sublist
  obtain ⟨selected, nodesSublist, projection⟩ := List.sublist_map_iff.mp sourceSublist
  obtain ⟨path, member, chosen⟩ := markedAllPaths_exists nodesSublist initial
  have same : word = markedPathWord path := projection.trans (congrArg (List.map MarkedScanNode.prime) chosen).symm
  let test := fun path : List MarkedScanNode × MarkedScanState => decide
    (ordinaryRosserPasses .upper (fun p => ordinaryPhysicalLabel length sample p / length) level (markedPathWord path))
  have stays : path ∈ (markedAllPaths (markedRootNodes cap) initial).filter test :=
    List.mem_filter.mpr ⟨member, decide_eq_true (same ▸ passes)⟩
  have sameFilter : ((markedSamplePaths cap possible certain).filter test) =
      (markedAllPaths (markedRootNodes cap) initial).filter test :=
    pilotMarkedPhysicalPruning left right positive strictCap possible certain rightGate sample unit
  rw [← sameFilter] at stays
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨path, (List.mem_filter.mp stays).1, same.symm⟩)

/-- The actual random upper Rosser principal for a physical low mark is
bounded by the selected finite row of the integer certificate. -/
theorem pilotMarkedRosserPrincipal_upper {number mark : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (above : Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)) < (mark : ℝ))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap
      (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))))).toFinset ⊆ coordinates)
    (possible certain : ℕ) (possiblePositive : 0 < possible) (certainPositive : 0 < certain)
    (lowerLevel : (certain : ℝ) / markedLabelScale ≤
      ordinaryMarkedLevel (Real.log (number : ℝ)) mark / Real.log (number : ℝ))
    (upperLevel : ordinaryMarkedLevel (Real.log (number : ℝ)) mark / Real.log (number : ℝ) ≤
      (possible : ℝ) / markedLabelScale) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let cap := ordinaryPilotRootCap cutoff
    let primes := ordinaryPrimePrefix ⌊cutoff⌋₊
    let common := rootPrimeProduct (rootPrimes cap)
    let table := markedGateSample cap possible certain
    (∫ sample, (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
          (ordinaryMarkedLevel length mark)) (primes.sort (· ≥ ·)) []).1
      ∂uniformLabelDraws coordinates) ≤
      ((table.positive : ℝ) - table.negative) / (16 * (common : ℝ)) := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let level := ordinaryMarkedLevel length mark / length
  let mass := markedRealPrincipalMass
  let accepted := fun sample : ↥coordinates → ℝ =>
    ordinaryRosserPasses .upper
      (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level
  have positive : 0 < length := by linarith
  have scalePositive : (0 : ℝ) < markedLabelScale := by norm_num [markedLabelScale]
  have levelPositive : 0 < level := (div_pos (Nat.cast_pos.mpr certainPositive) scalePositive).trans_le lowerLevel
  have scaledUpper : (markedLabelScale : ℝ) * level ≤ (possible : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ scalePositive).mp upperLevel
  have strict := markedLevel_strict_grid positive above
  have unfolds : ∀ sample : ↥coordinates → ℝ,
      (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
          (ordinaryMarkedLevel length mark)) ((ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)) []).1 =
        ordinaryRosserSum (ordinaryPhysicalDivisors length) mass (accepted sample) := by
    intro sample
    exact ordinaryRosserMass_eq_physicalWordSum .upper positive (sieveSample coordinates sample) rootPrimeDensity
  have admittedSubset : markedSampleDivisors cap possible certain ⊆ ordinaryPhysicalDivisors length := by
    intro word wordMem
    obtain ⟨path, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp wordMem)
    exact (pilotMarkedPhysicalWords numberPositive left right _).mpr (markedSamplePath_word_sublist member)
  have masks (sample : ↥coordinates → ℝ) (unit : ∀ p, 0 ≤ sieveSample coordinates sample p ∧
      sieveSample coordinates sample p ≤ 1) :
      ordinaryRosserSum (ordinaryPhysicalDivisors length) mass (accepted sample) =
        ordinaryRosserSum (markedSampleDivisors cap possible certain) mass (accepted sample) := by
    unfold ordinaryRosserSum
    symm
    apply Finset.sum_subset admittedSubset
    intro word inPhysical notAdmitted
    apply ite_eq_right
    intro passes
    exact notAdmitted (pilotMarkedPhysicalWord_kept left right levelPositive strict possible certain scaledUpper
      (sieveSample coordinates sample) unit word ((pilotMarkedPhysicalWords numberPositive left right word).mp inPhysical) passes)
  have gathered :
      (∫ sample, (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
          (ordinaryMarkedLevel length mark)) ((ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)) []).1
        ∂uniformLabelDraws coordinates) =
      ∫ sample, ordinaryRosserSum (markedSampleDivisors cap possible certain) mass (accepted sample)
        ∂uniformLabelDraws coordinates := by
    apply integral_congr_ae
    exact (ordinaryDraws_unit_ae coordinates).mono
      (fun sample unit => (unfolds sample).trans (masks sample unit))
  change (∫ sample, (rosserMass rootPrimeDensity
    (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
      (ordinaryMarkedLevel length mark)) ((ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)) []).1
    ∂uniformLabelDraws coordinates) ≤ _
  rw [gathered]
  exact pilotMarkedAdmittedPrincipal_upper left right coordinates fallback included possible certain
    possiblePositive certainPositive lowerLevel upperLevel

#print axioms pilotMarkedRosserPrincipal_upper
#print axioms pilotMarkedPhysicalWord_kept

end

end UnifiedSievePilot
