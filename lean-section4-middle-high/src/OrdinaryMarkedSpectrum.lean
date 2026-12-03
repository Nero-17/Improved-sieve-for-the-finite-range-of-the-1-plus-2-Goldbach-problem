import OrdinaryMarkedMoment
import PilotMarkedLogMass

namespace UnifiedSievePilot

open MeasureTheory Finset
open scoped Classical

noncomputable section

private theorem markedSpectrum_countWeight (possible certain : ℕ) (path : List MarkedScanNode × MarkedScanState) :
    (path.2.gateLower.filter fun gate => gate ≤ possible).length * path.2.absolute =
      (markedPathPrice possible certain path).absolute := by
  change (path.2.gateLower.filter fun gate => gate ≤ possible).length * path.2.absolute =
    path.2.absolute * (path.2.gateLower.filter fun gate => gate ≤ possible).length
  exact mul_comm _ _

private theorem markedSpectrum_countSum (possible certain : ℕ) (paths : List (List MarkedScanNode × MarkedScanState)) :
    (paths.map fun path => (markedPathPrice possible certain path).absolute).sum =
      (markedPathSum possible certain paths).absolute := by
  induction paths with
  | nil => rfl
  | cons path rest ih =>
    simpa only [List.map_cons, List.sum_cons, markedPathSum] using congrArg ((markedPathPrice possible certain path).absolute + ·) ih

private theorem markedSpectrum_tickSum (tick : ℕ → ℕ) (word : List ℕ) (scale : ℝ) :
    (((word.map tick).sum : ℕ) : ℝ) / scale = (word.map fun p => (tick p : ℝ) / scale).sum := by
  induction word with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]

private theorem markedSpectrum_wordLarge {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState} (member : path ∈ markedSamplePaths cap possible certain) :
    ∀ p ∈ (markedPathWord path).toFinset, 7 < p := by
  intro p belongs
  have source := List.mem_reverse.mp ((markedSamplePath_word_sublist member).subset (List.mem_toFinset.mp belongs))
  exact (of_decide_eq_true (List.mem_filter.mp source).2).1

private theorem markedSpectrum_wordMass {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState} (member : path ∈ markedSamplePaths cap possible certain) :
    (path.2.absolute : ℝ) = (rootPrimeProduct (rootPrimes cap) : ℝ) * ordinaryPositiveMass (markedPathWord path).toFinset := by
  have distinct : (markedPathWord path).Nodup := (markedSamplePath_word_sublist member).nodup
    (List.nodup_reverse.mpr (List.Nodup.filter _ List.nodup_range))
  rw [ordinaryPositiveMass, List.prod_toFinset _ distinct]
  exact markedSamplePath_absolute member

private theorem markedSpectrum_wordLog {cap possible certain : ℕ} (capUpper : cap ≤ 79)
    {path : List MarkedScanNode × MarkedScanState} (member : path ∈ markedSamplePaths cap possible certain) :
    ordinaryPositiveLogMoment (markedPathWord path).toFinset ≤
      ordinaryPositiveMass (markedPathWord path).toFinset * ((markedPathLogTicks pilotMarkedLogTick path : ℝ) / 100000000) := by
  have large := markedSpectrum_wordLarge member
  have distinct : (markedPathWord path).Nodup := (markedSamplePath_word_sublist member).nodup
    (List.nodup_reverse.mpr (List.Nodup.filter _ List.nodup_range))
  have ticks : markedPathLogTicks pilotMarkedLogTick path = ((markedPathWord path).map pilotMarkedLogTick).sum := by
    simp only [markedPathLogTicks, markedPathWord, List.map_map, Function.comp_def]
  rw [ordinaryPositiveLogMoment_eq _ (fun p belongs => (by decide : 3 < 7).trans (large p belongs)), ticks,
    markedSpectrum_tickSum, ← List.sum_toFinset _ distinct]
  apply mul_le_mul_of_nonneg_left _ (ordinaryPositiveMass_nonneg _ large)
  apply Finset.sum_le_sum
  intro p pMember
  have source := List.mem_reverse.mp ((markedSamplePath_word_sublist member).subset (List.mem_toFinset.mp pMember))
  have atMost : p < 79 + 1 := (List.mem_range.mp (List.mem_filter.mp source).1).trans_le (Nat.succ_le_succ capUpper)
  have entry : p ∈ rootPrimes 79 := List.mem_filter.mpr ⟨List.mem_range.mpr atMost, (List.mem_filter.mp source).2⟩
  exact pilotMarkedLogTick_upper entry

/-- For a true marked Rosser gate the two positive tail moments are priced
by the exact same admitted integer path family and its log ticks. -/
theorem ordinaryMarkedTailSpectrum_upper {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ)) (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap
      (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))))).toFinset ⊆ coordinates)
    {level : ℝ} (positive : 0 < level) (strictCap : (markedLabelScale : ℝ) * level < 3812500000)
    (possible certain : ℕ) (possiblePositive : 0 < possible) (certainPositive : 0 < certain) (gateOrder : certain ≤ possible)
    (lowerLevel : (certain : ℝ) / markedLabelScale ≤ level) (upperLevel : level ≤ (possible : ℝ) / markedLabelScale) :
    let length := Real.log (number : ℝ)
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let primes := (rootPrimes cap).toFinset
    let μ := uniformLabelDraws coordinates
    let common := (rootPrimeProduct (rootPrimes cap) : ℝ)
    let event := fun d : Finset ℕ => ordinaryMarkedWordEvent coordinates length level (d.sort (· ≥ ·))
    (∑ d ∈ primes.powerset, μ.real (event d) * ordinaryPositiveMass d) ≤
      ((markedGateSample cap possible certain).absolute : ℝ) / (16 * common) ∧
    (∑ d ∈ primes.powerset, μ.real (event d) * ordinaryPositiveLogMoment d) ≤
      (markedGateLogMoment cap possible pilotMarkedLogTick : ℝ) / (16 * (common * 100000000)) := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let common := (rootPrimeProduct (rootPrimes cap) : ℝ)
  let paths := markedSamplePaths cap possible certain
  let count := fun path : List MarkedScanNode × MarkedScanState => (path.2.gateLower.filter fun gate => gate ≤ possible).length
  have casesCap : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  have capUpper : cap ≤ 79 := by rcases casesCap with same | same <;> simp [same]
  have commonPositive : 0 < common := by
    apply Nat.cast_pos.mpr
    rcases casesCap with same | same
    · rw [same, pilotRootPrimes73]; decide +kernel
    · rw [same, pilotRootPrimes79]; decide +kernel
  have base (weight : Finset ℕ → ℝ) (nonnegative : ∀ d, (∀ p ∈ d, 7 < p) → 0 ≤ weight d) :=
    ordinaryMarkedMoment_paths_upper numberPositive left right coordinates fallback included positive strictCap possible certain
      possiblePositive certainPositive lowerLevel upperLevel weight nonnegative
  have absPaths := ordinaryMarkedMoment_integer_transport paths count (fun p => p.2.absolute)
    (fun p => ordinaryPositiveMass (markedPathWord p).toFinset) commonPositive (fun path member => by
      rw [markedSpectrum_wordMass member]
      change _ ≤ common * _ / common
      exact (show _ = common * _ / common by
        symm
        apply (div_eq_iff commonPositive.ne').2
        ring).le)
  have logPaths := ordinaryMarkedMoment_integer_transport paths count
    (fun p => p.2.absolute * markedPathLogTicks pilotMarkedLogTick p)
    (fun p => ordinaryPositiveLogMoment (markedPathWord p).toFinset)
    (mul_pos commonPositive (by norm_num : (0 : ℝ) < 100000000)) (fun path member => by
      apply (markedSpectrum_wordLog capUpper member).trans_eq
      rw [Nat.cast_mul, markedSpectrum_wordMass member]
      change _ = common * _ * _ / (common * 100000000)
      field_simp [commonPositive.ne'])
  constructor
  · refine (base ordinaryPositiveMass ordinaryPositiveMass_nonneg).trans (absPaths.trans_eq ?_)
    dsimp only [count]
    simp_rw [markedSpectrum_countWeight possible certain]
    rw [markedSpectrum_countSum, markedGateSample_eq_pathSum]
  · refine (base ordinaryPositiveLogMoment ordinaryPositiveLogMoment_nonneg).trans (logPaths.trans_eq ?_)
    dsimp only [count]
    simp_rw [← Nat.mul_assoc, markedSpectrum_countWeight possible certain]
    rw [← markedGateLogMoment_eq_pathSum _ _ _ gateOrder pilotMarkedLogTick]

#print axioms ordinaryMarkedTailSpectrum_upper

end

end UnifiedSievePilot
