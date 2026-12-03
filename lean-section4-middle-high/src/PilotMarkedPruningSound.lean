import PilotMarkedMassScan
import PilotMarkedSlabAxis

namespace UnifiedSievePilot

def markedStartingState (common : ℕ) : MarkedScanState :=
  ⟨0, 0, 0, List.replicate 16 0, List.replicate 16 0, common, common⟩

theorem markedLabel_exists {α : Type*} (word : List RootCorner)
    (distinct : (word.map RootCorner.prime).Nodup) (value : RootCorner → α) (fallback : α) :
    ∃ label : ℕ → α, ∀ item ∈ word, label item.prime = value item := by
  classical
  induction word with
  | nil => exact ⟨fun _ => fallback, by simp⟩
  | cons item tail ih =>
    have unique := List.nodup_cons.mp distinct
    obtain ⟨rest, required⟩ := ih unique.2
    refine ⟨fun prime => if prime = item.prime then value item else rest prime, ?_⟩
    intro current member
    rcases List.mem_cons.mp member with rfl | other
    · simp
    · have different : current.prime ≠ item.prime := by
        intro same
        exact unique.1 (same ▸ List.mem_map_of_mem other)
      simp [different, required current other]

theorem markedTestFunction_upper (position : ℕ) :
    markedTestFunction true position = true ↔ OrdinaryParity.upper.tested position := by
  simp [markedTestFunction, OrdinaryParity.tested]

private theorem ordinaryRosserPassesFrom_prefix (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level : ℝ) (initialWord suffix : List ℕ) :
    ∀ position total, ordinaryRosserPassesFrom parity label level position total (initialWord ++ suffix) →
      ordinaryRosserPassesFrom parity label level position total initialWord := by
  induction initialWord with
  | nil => intro position total accepted; simp [ordinaryRosserPassesFrom]
  | cons prime rest ih =>
    intro position total passed
    simp only [List.cons_append, ordinaryRosserPassesFrom] at passed ⊢
    exact ⟨passed.1, ih _ _ passed.2⟩

theorem ordinaryRosserPasses_prefix (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level : ℝ) (initialWord suffix : List ℕ)
    (accepted : ordinaryRosserPasses parity label level (initialWord ++ suffix)) :
    ordinaryRosserPasses parity label level initialWord :=
  ordinaryRosserPassesFrom_prefix parity label level initialWord suffix _ _ accepted

/-- A true tested initialWord always survives the numeric lower-corner check.
The 0.38125 maximum is the level left after inserting a real low mark. -/
theorem markedFoldWord_keeps_actual (denominator common possible certain : ℕ)
    (word : List RootCorner) (distinct : (word.map RootCorner.prime).Nodup)
    (label : ℕ → ℝ) (level : ℝ) (levelPositive : 0 < level)
    (levelMaximum : level ≤ (possible : ℝ)) (markConsumesLevel : level < (3812500000 : ℝ))
    (bounds : ∀ item ∈ word, (markedSlabLower denominator item 0 : ℝ) ≤ label item.prime ∧
      label item.prime ≤ (markedSlabUpper denominator item 16 : ℝ))
    (accepted : ordinaryRosserPasses .upper label level (word.map RootCorner.prime)) :
    markedCanKeepPrefix possible certain (word.map (markedScanNodeFor denominator))
      (markedStartingState common) := by
  obtain ⟨lower, lowerTicks⟩ := markedLabel_exists word distinct
    (fun item => markedSlabLower denominator item 0) 0
  obtain ⟨upper, upperTicks⟩ := markedLabel_exists word distinct
    (fun item => markedSlabUpper denominator item 16) 0
  have grid : ∀ p ∈ word.map RootCorner.prime, (lower p : ℝ) ≤ label p ∧ label p ≤ (upper p : ℝ) := by
    intro prime member
    obtain ⟨item, itemMem, rfl⟩ := List.mem_map.mp member
    simpa only [lowerTicks item itemMem, upperTicks item itemMem] using bounds item itemMem
  have absoluteGate := markedFoldWord_gateVector denominator false word (markedStartingState common)
    (fun _ => 0) (by rfl)
  have head := congrArg (fun vector : List ℕ => vector.headD 0) absoluteGate
  change (markedFoldNodes (word.map (markedScanNodeFor denominator))
    (markedStartingState common)).gateLower.headD 0 = markedSupportGate denominator true false 0 word 0 0 0 0 at head
  rw [markedSupportGate_lower_zero_eq_integer denominator true word distinct lower lowerTicks] at head
  have below := (ordinaryMarkedStrictTest_from_integerGates .upper (markedTestFunction true)
    markedTestFunction_upper lower upper label (word.map RootCorner.prime) grid levelPositive
    le_rfl le_rfl).2 accepted
  rw [← head] at below
  change (markedFoldNodes (word.map (markedScanNodeFor denominator))
      (markedStartingState common)).gateLower.headD 0 < 3812500000 ∧
    (markedFoldNodes (word.map (markedScanNodeFor denominator))
      (markedStartingState common)).gateLower.headD 0 ≤ max possible certain
  constructor
  · exact_mod_cast below.trans markConsumesLevel
  · exact (show (markedFoldNodes (word.map (markedScanNodeFor denominator))
      (markedStartingState common)).gateLower.headD 0 ≤ possible by
        exact_mod_cast below.le.trans levelMaximum).trans (le_max_left _ _)

#print axioms ordinaryRosserPasses_prefix
#print axioms markedFoldWord_keeps_actual

end UnifiedSievePilot
