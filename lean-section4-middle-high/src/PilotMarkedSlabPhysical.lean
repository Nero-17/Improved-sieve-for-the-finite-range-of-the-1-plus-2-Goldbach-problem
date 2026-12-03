import PilotMarkedPhysicalPruning
import OrdinaryMarkedSigned

namespace UnifiedSievePilot

open scoped Classical

def markedChosenAxis (word : List RootCorner) (fallback : ℕ) : ℕ :=
  (markedLastTestPrime true word 0).getD fallback

noncomputable def markedPhysicalSlabSample (word : List RootCorner) (fallback : ℕ)
    (sampleUpper : Bool) (part : Fin 16) : ℕ → ℝ :=
  if sampleUpper then ordinaryUpperSlabSample (markedChosenAxis word fallback) part
  else ordinaryLowerSlabSample (markedChosenAxis word fallback) part

private theorem markedSlabStep_le {axis : Option ℕ} (sampleUpper : Bool) (part : Fin 16) (prime : ℕ) :
    markedSlabStep axis sampleUpper part.val prime ≤ 16 := by
  have bound := part.isLt
  unfold markedSlabStep
  split <;> split <;> omega

private theorem markedPhysicalSlabSample_eq {word : List RootCorner} (fallback : ℕ)
    (sampleUpper : Bool) (part : Fin 16) {item : RootCorner} (member : item ∈ word) :
    markedPhysicalSlabSample word fallback sampleUpper part item.prime =
      (markedSlabStep (markedLastTestPrime true word 0) sampleUpper part.val item.prime : ℝ) / 16 := by
  cases axis : markedLastTestPrime true word 0 with
  | none =>
    have impossible := markedLastTestPrime_upper_none axis
    simp [impossible] at member
  | some prime =>
    cases sampleUpper <;>
      by_cases used : item.prime = prime
    all_goals
      first
      | subst prime
        simp [markedPhysicalSlabSample, markedChosenAxis, markedSlabStep, axis,
          ordinaryLowerSlabSample, ordinaryUpperSlabSample]
      | have reverse : prime ≠ item.prime := Ne.symm used
        norm_num [markedPhysicalSlabSample, markedChosenAxis, markedSlabStep, axis, used, reverse,
          ordinaryLowerSlabSample, ordinaryUpperSlabSample]

/-- Physical samples in each selected slab and their outward integer Rosser
tests use precisely the same labels and the same strict threshold. -/
theorem pilotMarkedSlabGatePhysical {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (word : List RootCorner)
    (subset : word.Sublist (rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1).reverse)
    (fallback : ℕ) (sampleUpper : Bool) (part : Fin 16) (tick : ℕ) (tickPositive : 0 < tick) :
    let denominator := 32 * rootPrimeProduct
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))))
    let label := fun prime =>
      ordinaryPhysicalLabel length (markedPhysicalSlabSample word fallback sampleUpper part) prime / length
    let level := (tick : ℝ) / markedLabelScale
    let gate := markedSupportGate denominator true sampleUpper part.val word 0 0 0 0
    if sampleUpper then
      gate < tick → ordinaryRosserPasses .upper label level (word.map RootCorner.prime)
    else
      ordinaryRosserPasses .upper label level (word.map RootCorner.prime) → gate < tick := by
  dsimp only
  let denominator := 32 * rootPrimeProduct
    (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))))
  let sample := markedPhysicalSlabSample word fallback sampleUpper part
  let label := fun prime => ordinaryPhysicalLabel length sample prime / length
  let scale : ℝ := markedLabelScale
  let level : ℝ := (tick : ℝ) / scale
  let step := fun item : RootCorner => markedSlabStep (markedLastTestPrime true word 0) sampleUpper part.val item.prime
  have distinct := markedRootWords_primeDistinct subset
  obtain ⟨lower, lowTick⟩ := markedLabel_exists word distinct
    (fun item => markedSlabLower denominator item (step item)) 0
  obtain ⟨upper, highTick⟩ := markedLabel_exists word distinct
    (fun item => markedSlabUpper denominator item (step item)) 0
  have bounds : ∀ p ∈ word.map RootCorner.prime, (lower p : ℝ) ≤ scale * label p ∧
      scale * label p ≤ (upper p : ℝ) := by
    intro p pMem
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp pMem
    have physical :=
      markedPhysicalSlabBounds left right sample item
        (List.mem_reverse.mp (subset.subset member)) (step item) (markedSlabStep_le _ _ _)
        (markedPhysicalSlabSample_eq fallback sampleUpper part member)
    simpa only [lowTick item member, highTick item member] using physical
  have scaling : 0 < scale := by norm_num [scale, markedLabelScale]
  have cancel : scale * level = (tick : ℝ) := by
    dsimp [level]
    field_simp [scaling.ne']
  have equivalence : ordinaryRosserPasses .upper (fun p => scale * label p) (tick : ℝ)
        (word.map RootCorner.prime) ↔
      ordinaryRosserPasses .upper label level (word.map RootCorner.prime) := by
    rw [← cancel]
    simpa only [ordinaryRosserPasses, mul_zero] using
      ordinaryRosserPassesFrom_scale_iff .upper label level scale scaling (word.map RootCorner.prime) 1 0
  have strict := ordinaryMarkedStrictTest_from_integerGates .upper (markedTestFunction true)
    markedTestFunction_upper lower upper (fun p => scale * label p) (word.map RootCorner.prime)
    bounds (Nat.cast_pos.mpr tickPositive) le_rfl le_rfl
  change (if sampleUpper then
    markedSupportGate denominator true sampleUpper part.val word 0 0 0 0 < tick →
      ordinaryRosserPasses .upper label level (word.map RootCorner.prime)
    else ordinaryRosserPasses .upper label level (word.map RootCorner.prime) →
      markedSupportGate denominator true sampleUpper part.val word 0 0 0 0 < tick)
  cases sampleUpper with
  | false =>
    intro realPass
    have gate := markedSupportGate_eq_integer_slab denominator true false part.val word distinct lower
      (fun item member => by simpa [step] using lowTick item member)
    change markedSupportGate denominator true false part.val word 0 0 0 0 < tick
    rw [gate]
    exact_mod_cast strict.2 (equivalence.mpr realPass)
  | true =>
    intro integerPass
    have gate := markedSupportGate_eq_integer_slab denominator true true part.val word distinct upper
      (fun item member => by simpa [step] using highTick item member)
    apply equivalence.mp
    apply strict.1
    rw [← gate]
    exact_mod_cast integerPass

private theorem markedSlab_card_count (gate : ℕ → ℕ) (tested : ℕ → Prop)
    [DecidablePred tested] :
    (((List.range 16).map gate).filter fun value => decide (tested value)).length =
      (Finset.univ.filter fun part : Fin 16 => tested (gate part.val)).card := by
  have copied : ((List.finRange 16).map Fin.val) = List.range 16 := by decide +kernel
  have distinct : (List.finRange 16).Nodup := by decide +kernel
  let words := (List.finRange 16).filter fun part => decide (tested (gate part.val))
  have wordSet : words.toFinset = (Finset.univ.filter fun part : Fin 16 => tested (gate part.val)) := by
    ext part
    simp [words]
  rw [← wordSet, List.toFinset_card_of_nodup (distinct.filter _)]
  simp only [← copied, words, List.map_map, List.filter_map, List.length_map, Function.comp_def]

/-- The two integer counts bound the real slab counts in the directions
needed by positive and negative terms of the ordinary marked sum. -/
theorem pilotMarkedSlabCounts_ticks {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (word : List RootCorner)
    (subset : word.Sublist (rootCorners
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))) 1).reverse)
    (fallback possible certain : ℕ) (possiblePositive : 0 < possible) (certainPositive : 0 < certain) :
    let denominator := 32 * rootPrimeProduct
      (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))))
    let lowerGates := (List.range 16).map fun part => markedSupportGate denominator true false part word 0 0 0 0
    let upperGates := (List.range 16).map fun part => markedSupportGate denominator true true part word 0 0 0 0
    ordinaryPossibleSlabCount (markedChosenAxis word fallback) .upper length
      ((possible : ℝ) / markedLabelScale) (word.map RootCorner.prime) ≤
        (lowerGates.filter fun gate => gate ≤ possible).length ∧
    (upperGates.filter fun gate => gate < certain).length ≤
      ordinaryCertainSlabCount (markedChosenAxis word fallback) .upper length
        ((certain : ℝ) / markedLabelScale) (word.map RootCorner.prime) := by
  dsimp only
  constructor
  · rw [markedSlab_card_count]
    unfold ordinaryPossibleSlabCount
    apply Finset.card_le_card
    intro part member
    have physical := (Finset.mem_filter.mp member).2
    have integer := pilotMarkedSlabGatePhysical left right word subset fallback false part
      possible possiblePositive
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (integer physical).le⟩
  · rw [markedSlab_card_count]
    unfold ordinaryCertainSlabCount
    apply Finset.card_le_card
    intro part member
    have integer := (Finset.mem_filter.mp member).2
    have physical := pilotMarkedSlabGatePhysical left right word subset fallback true part
      certain certainPositive
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, physical integer⟩

#print axioms pilotMarkedSlabGatePhysical
#print axioms pilotMarkedSlabCounts_ticks

end UnifiedSievePilot
