import OrdinaryAveragedSpectrum
import PilotMarkedPrincipalActual

namespace UnifiedSievePilot

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

def ordinaryMarkedWordEvent (coordinates : Finset ℕ) (length level : ℝ) (word : List ℕ) : Set (↥coordinates → ℝ) :=
  {sample | ordinaryRosserPasses .upper (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level word}

private theorem markedMoment_list_le {α : Type*} (paths : List α) (lower upper : α → ℝ)
    (bound : ∀ path ∈ paths, lower path ≤ upper path) : (paths.map lower).sum ≤ (paths.map upper).sum := by
  induction paths with
  | nil => simp
  | cons path rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (bound path List.mem_cons_self) (ih fun entry member => bound entry (List.mem_cons_of_mem _ member))

private theorem markedMoment_physicalWords {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ)) (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (coordinates : Finset ℕ) (level : ℝ) (weight : Finset ℕ → ℝ) :
    let length := Real.log (number : ℝ)
    let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
    let μ := uniformLabelDraws coordinates
    (∑ d ∈ primes.powerset, μ.real (ordinaryMarkedWordEvent coordinates length level (d.sort (· ≥ ·))) * weight d) =
      ∑ word ∈ ordinaryPhysicalDivisors length,
        μ.real (ordinaryMarkedWordEvent coordinates length level word) * weight word.toFinset := by
  dsimp only
  have divisorList := ordinaryPilotPhysicalDivisors_eq positive left right
  dsimp only at divisorList
  rw [divisorList, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro d _
    have same : (d.sort (· ≥ ·)).toFinset = d := by
      ext p
      exact (List.mem_toFinset.trans (Finset.mem_sort _))
    rw [same]
  · intro a _ b _ equal
    ext p
    change a.sort (· ≥ ·) = b.sort (· ≥ ·) at equal
    exact (Finset.mem_sort _).symm.trans ((congrArg (p ∈ ·) equal).to_iff.trans (Finset.mem_sort _))

private theorem markedMoment_possibleCount {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset ⊆ coordinates)
    {possible certain : ℕ} (possiblePositive : 0 < possible) (certainPositive : 0 < certain)
    {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedSamplePaths (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))) possible certain) :
    ordinaryPossibleSlabCount (markedWordAxis coordinates fallback (markedPathWord path)) .upper length
        ((possible : ℝ) / markedLabelScale) (markedPathWord path) ≤
      (path.2.gateLower.filter fun gate => gate ≤ possible).length := by
  obtain ⟨corners, subset, copied⟩ := markedSamplePath_lift member
  have wordEq : markedPathWord path = corners.map RootCorner.prime := by
    simp only [markedPathWord, copied, List.map_map]
    rfl
  have uses : ∀ p ∈ corners.map RootCorner.prime, p ∈ coordinates := by
    rw [← wordEq]
    intro p wordMem
    exact included (List.mem_toFinset.mpr (List.mem_reverse.mp ((markedSamplePath_word_sublist member).subset wordMem)))
  have axisEq := markedWordAxis_val fallback corners uses
  have counters := pilotMarkedSlabCounts_ticks left right corners subset fallback.val possible certain possiblePositive certainPositive
  have lowerGates := markedSamplePath_gates member corners copied false
  change path.2.gateLower = _ at lowerGates
  rw [wordEq, axisEq, lowerGates]
  exact counters.1

/-- Every positive weighted tail moment for the physical upper Rosser sieve
is bounded by the finite list of admitted paths with their possible-slab counts. -/
theorem ordinaryMarkedMoment_paths_upper {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ)) (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap
      (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))))).toFinset ⊆ coordinates)
    {level : ℝ} (positive : 0 < level) (strictCap : (markedLabelScale : ℝ) * level < 3812500000)
    (possible certain : ℕ) (possiblePositive : 0 < possible) (certainPositive : 0 < certain)
    (lowerLevel : (certain : ℝ) / markedLabelScale ≤ level) (upperLevel : level ≤ (possible : ℝ) / markedLabelScale)
    (weight : Finset ℕ → ℝ) (weightNonnegative : ∀ divisor, (∀ p ∈ divisor, 7 < p) → 0 ≤ weight divisor) :
    let length := Real.log (number : ℝ)
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let primes := (rootPrimes cap).toFinset
    let μ := uniformLabelDraws coordinates
    (∑ d ∈ primes.powerset, μ.real (ordinaryMarkedWordEvent coordinates length level (d.sort (· ≥ ·))) * weight d) ≤
      ((markedSamplePaths cap possible certain).map fun path =>
        ((path.2.gateLower.filter fun gate => gate ≤ possible).length : ℝ) / 16 *
          weight (markedPathWord path).toFinset).sum := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let μ := uniformLabelDraws coordinates
  let event := ordinaryMarkedWordEvent coordinates length level
  let admitted := markedSampleDivisors cap possible certain
  let paths := markedSamplePaths cap possible certain
  let axis := markedWordAxis coordinates fallback
  have lengthPositive : 0 < length := by linarith only [left]
  have scalePositive : (0 : ℝ) < markedLabelScale := by norm_num [markedLabelScale]
  have scaledUpper : (markedLabelScale : ℝ) * level ≤ (possible : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ scalePositive).mp upperLevel
  have admittedSubset : admitted ⊆ ordinaryPhysicalDivisors length := by
    intro word wordMem
    obtain ⟨path, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp wordMem)
    exact (pilotMarkedPhysicalWords numberPositive left right _).mpr (markedSamplePath_word_sublist member)
  have takes (sample : ↥coordinates → ℝ) (unit : ∀ p, 0 ≤ sieveSample coordinates sample p ∧ sieveSample coordinates sample p ≤ 1) :
      (∑ word ∈ admitted, (event word).indicator (fun _ => weight word.toFinset) sample) =
      ∑ word ∈ ordinaryPhysicalDivisors length, (event word).indicator (fun _ => weight word.toFinset) sample := by
    apply Finset.sum_subset admittedSubset
    intro word member outside
    apply Set.indicator_of_notMem
    intro accepted
    exact outside (pilotMarkedPhysicalWord_kept left right positive strictCap possible certain scaledUpper
      (sieveSample coordinates sample) unit word ((pilotMarkedPhysicalWords numberPositive left right word).mp member) accepted)
  have physicalAverage := ordinaryWeightedAcceptance_integral coordinates .upper length level
    (ordinaryPhysicalDivisors length) id (fun word => weight word.toFinset)
  have admittedAverage := ordinaryWeightedAcceptance_integral coordinates .upper length level
    admitted id (fun word => weight word.toFinset)
  have pruned : (∑ word ∈ ordinaryPhysicalDivisors length, μ.real (event word) * weight word.toFinset) =
      ∑ word ∈ admitted, μ.real (event word) * weight word.toFinset := by
    refine physicalAverage.2.symm.trans ?_
    exact (integral_congr_ae ((ordinaryDraws_unit_ae coordinates).mono (fun sample unit => (takes sample unit).symm))).trans admittedAverage.2
  rw [markedMoment_physicalWords numberPositive left right coordinates level weight, pruned]
  change ∑ word ∈ (paths.map markedPathWord).toFinset, μ.real (event word) * weight word.toFinset ≤ _
  rw [List.sum_toFinset _ (markedSamplePaths_words_nodup cap possible certain), List.map_map]
  apply markedMoment_list_le
  intro path member
  have support := (pilotMarkedPhysicalWords numberPositive left right (markedPathWord path)).mpr
    (markedSamplePath_word_sublist member)
  have prime (p : ℕ) (pMember : p ∈ markedPathWord path) := ordinaryPhysicalDivisors_prime support pMember
  have strata := ordinaryStratifiedRosserProbability coordinates (axis (markedPathWord path)) .upper lengthPositive
    lowerLevel upperLevel (markedPathWord path) (fun p pMember => (by decide : 2 < 7).trans (prime p pMember).1)
  have possibleCount := markedMoment_possibleCount left right coordinates fallback included possiblePositive certainPositive member
  have probability : μ.real (event (markedPathWord path)) ≤ ((path.2.gateLower.filter fun gate => gate ≤ possible).length : ℝ) / 16 :=
    strata.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast possibleCount) (by norm_num))
  exact mul_le_mul_of_nonneg_right probability (weightNonnegative _ (fun p belongs => (prime p (List.mem_toFinset.mp belongs)).1))

theorem ordinaryPositiveMass_nonneg (divisor : Finset ℕ) (large : ∀ p ∈ divisor, 7 < p) :
    0 ≤ ordinaryPositiveMass divisor := by
  unfold ordinaryPositiveMass
  apply Finset.prod_nonneg
  intro p member
  have realLarge : (7 : ℝ) < p := by exact_mod_cast large p member
  have denominatorPositive : 0 < (p : ℝ) - 1 := by linarith only [realLarge]
  unfold ordinaryPrimeDensity
  rw [mul_one_div]
  exact sub_nonneg.mpr ((div_le_one denominatorPositive).2 (by linarith only [realLarge]))

theorem ordinaryPositiveLogMoment_nonneg (divisor : Finset ℕ) (large : ∀ p ∈ divisor, 7 < p) :
    0 ≤ ordinaryPositiveLogMoment divisor := by
  rw [ordinaryPositiveLogMoment_eq divisor (fun p member => (by decide : 3 < 7).trans (large p member))]
  refine mul_nonneg (ordinaryPositiveMass_nonneg divisor large) (Finset.sum_nonneg fun p member => ?_)
  have realLarge : (7 : ℝ) < p := by exact_mod_cast large p member
  have logNonnegative := Real.log_nonneg (show (1 : ℝ) ≤ p by linarith only [realLarge])
  exact div_nonneg (mul_nonneg logNonnegative (by linarith only [realLarge])) (by linarith only [realLarge])

/-- Replace each positive real weight by its integer envelope and combine the
slab and weight denominators without rounding a second time. -/
theorem ordinaryMarkedMoment_integer_transport {α : Type*} (paths : List α)
    (count integerWeight : α → ℕ) (weight : α → ℝ) {denominator : ℝ} (positive : 0 < denominator)
    (enclosure : ∀ path ∈ paths, weight path ≤ (integerWeight path : ℝ) / denominator) :
    (paths.map fun path => (count path : ℝ) / 16 * weight path).sum ≤
      ((paths.map fun path => count path * integerWeight path).sum : ℝ) / (16 * denominator) := by
  induction paths with
  | nil => simp
  | cons path rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_div]
    apply add_le_add _ (ih fun entry member => enclosure entry (List.mem_cons_of_mem _ member))
    exact (mul_le_mul_of_nonneg_left (enclosure path List.mem_cons_self) (div_nonneg (Nat.cast_nonneg _) (by norm_num))).trans_eq (by
      field_simp [positive.ne'])

#print axioms ordinaryMarkedMoment_paths_upper
#print axioms ordinaryMarkedMoment_integer_transport

end

end UnifiedSievePilot
