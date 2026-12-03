import PilotMarkedPathWeight
import PilotMarkedSlabPhysical

namespace UnifiedSievePilot

open MeasureTheory
open scoped Classical

noncomputable section

def markedLastTestWord (upper : Bool) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | prime :: tail, depth =>
    match markedLastTestWord upper tail (depth + 1) with
    | some selected => some selected
    | none => if markedTestFunction upper (depth + 1) then some prime else none

theorem markedLastTestWord_map (upper : Bool) (corners : List RootCorner) (depth : ℕ) :
    markedLastTestWord upper (corners.map RootCorner.prime) depth = markedLastTestPrime upper corners depth := by
  induction corners generalizing depth with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, markedLastTestWord, markedLastTestPrime, ih]
    rfl

def markedWordAxis (coordinates : Finset ℕ) (fallback : ↥coordinates) (word : List ℕ) : ↥coordinates :=
  let axis := (markedLastTestWord true word 0).getD fallback.val
  if member : axis ∈ coordinates then ⟨axis, member⟩ else fallback

theorem markedWordAxis_val {coordinates : Finset ℕ} (fallback : ↥coordinates) (corners : List RootCorner)
    (included : ∀ p ∈ corners.map RootCorner.prime, p ∈ coordinates) :
    (markedWordAxis coordinates fallback (corners.map RootCorner.prime)).val =
      markedChosenAxis corners fallback.val := by
  have axisBelongs : markedChosenAxis corners fallback.val ∈ coordinates := by
    unfold markedChosenAxis
    cases selected : markedLastTestPrime true corners 0 with
    | none => simpa only [Option.getD_none] using fallback.property
    | some prime => exact included prime (markedLastTestPrime_mem true selected)
  simp [markedWordAxis, markedLastTestWord_map, markedChosenAxis] at *
  simp [axisBelongs]

def markedRealPrincipalMass (word : List ℕ) : ℝ := (word.map rootPrimeDensity).prod

private theorem markedWord_all_large {cap : ℕ} {word : List ℕ}
    (sublist : word.Sublist (rootPrimes cap).reverse) :
    ∀ p ∈ word, 2 < p := by
  intro p belongs
  have source := List.mem_reverse.mp (sublist.subset belongs)
  have certified : 7 < p ∧ p.Prime := by simpa [rootPrimes] using (List.mem_filter.mp source).2
  omega

private theorem markedRealPrincipalMass_nonneg (word : List ℕ) (large : ∀ p ∈ word, 2 < p) :
    0 ≤ markedRealPrincipalMass word := by
  unfold markedRealPrincipalMass
  apply List.prod_nonneg
  intro value member
  obtain ⟨p, belongs, rfl⟩ := List.mem_map.mp member
  have pLarge : (2 : ℝ) < p := by exact_mod_cast large p belongs
  exact div_nonneg zero_le_one (by linarith)

private theorem markedPathPrice_signed (possible certain : ℕ) (path : List MarkedScanNode × MarkedScanState) :
    ((markedPathPrice possible certain path).positive : ℝ) -
        (markedPathPrice possible certain path).negative =
      if path.2.depth % 2 = 0 then
        (path.2.principal : ℝ) * ((path.2.gateLower.filter fun gate => gate ≤ possible).length : ℝ)
      else -((path.2.principal : ℝ) * ((path.2.gateUpper.filter fun gate => gate < certain).length : ℝ)) := by
  have shape : markedPathPrice possible certain path =
      ⟨if path.2.depth % 2 = 0 then
          path.2.principal * (path.2.gateLower.filter fun gate => gate ≤ possible).length else 0,
        if path.2.depth % 2 = 1 then
          path.2.principal * (path.2.gateUpper.filter fun gate => gate < certain).length else 0,
        path.2.absolute * (path.2.gateLower.filter fun gate => gate ≤ possible).length⟩ := rfl
  rw [shape]
  by_cases even : path.2.depth % 2 = 0
  · have odd : path.2.depth % 2 ≠ 1 := by omega
    simp [even, odd]
  · have odd : path.2.depth % 2 = 1 := by omega
    simp [even, odd]

private theorem markedPathPrice_sum (possible certain : ℕ) (divisor : ℝ)
    (paths : List (List MarkedScanNode × MarkedScanState)) :
    (paths.map fun path => (((markedPathPrice possible certain path).positive : ℝ) -
      (markedPathPrice possible certain path).negative) / divisor).sum =
        (((markedPathSum possible certain paths).positive : ℝ) -
          (markedPathSum possible certain paths).negative) / divisor := by
  induction paths with
  | nil => simp [markedPathSum]
  | cons path tail ih =>
    simp only [List.map_cons, List.sum_cons, ih, markedPathSum, Nat.cast_add]
    ring

private theorem listMarkedSum_le {α : Type*} (words : List α) (first second : α → ℝ)
    (bound : ∀ word ∈ words, first word ≤ second word) :
    (words.map first).sum ≤ (words.map second).sum := by
  induction words with
  | nil => simp
  | cons word tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (bound word (by simp)) (ih fun entry member => bound entry (List.mem_cons_of_mem _ member))

/-- The random signed principal over the admitted physical words is bounded
by the integer table at the outward band thresholds. -/
theorem pilotMarkedAdmittedPrincipal_upper {length level : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset ⊆ coordinates)
    (possible certain : ℕ) (possiblePositive : 0 < possible) (certainPositive : 0 < certain)
    (lowerLevel : (certain : ℝ) / markedLabelScale ≤ level)
    (upperLevel : level ≤ (possible : ℝ) / markedLabelScale) :
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let common := rootPrimeProduct (rootPrimes cap)
    let table := markedGateSample cap possible certain
    (∫ sample, ordinaryRosserSum (markedSampleDivisors cap possible certain) markedRealPrincipalMass
      (ordinaryRosserPasses .upper
        (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length) level)
      ∂uniformLabelDraws coordinates) ≤
      ((table.positive : ℝ) - table.negative) / (16 * (common : ℝ)) := by
  dsimp only
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let common := rootPrimeProduct (rootPrimes cap)
  let paths := markedSamplePaths cap possible certain
  let axis := markedWordAxis coordinates fallback
  let price := fun word : List ℕ =>
    if word.length % 2 = 0 then
      ((ordinaryPossibleSlabCount (axis word) .upper length ((possible : ℝ) / markedLabelScale) word : ℝ) / 16) *
        markedRealPrincipalMass word
    else -(((ordinaryCertainSlabCount (axis word) .upper length ((certain : ℝ) / markedLabelScale) word : ℝ) / 16) *
      markedRealPrincipalMass word)
  have lengthPositive : 0 < length := by linarith
  have support : ∀ word ∈ markedSampleDivisors cap possible certain, ∀ p ∈ word, 2 < p := by
    intro word belongs
    obtain ⟨path, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp belongs)
    exact markedWord_all_large (markedSamplePath_word_sublist member)
  have tableBound := ordinaryStratifiedSignedSum_upper coordinates axis .upper lengthPositive
    lowerLevel upperLevel (markedSampleDivisors cap possible certain) markedRealPrincipalMass
    (fun word belongs => markedRealPrincipalMass_nonneg word (support word belongs)) support
  apply tableBound.trans
  change ∑ word ∈ (paths.map markedPathWord).toFinset, price word ≤ _
  rw [List.sum_toFinset _ (markedSamplePaths_words_nodup cap possible certain),
    List.map_map, markedGateSample_eq_pathSum, ← markedPathPrice_sum]
  apply listMarkedSum_le
  intro path member
  obtain ⟨corners, subset, copied⟩ := markedSamplePath_lift member
  have equal : markedPathWord path = corners.map RootCorner.prime := by
    simp only [markedPathWord, copied, List.map_map]
    rfl
  have uses : ∀ p ∈ corners.map RootCorner.prime, p ∈ coordinates := by
    rw [← equal]
    intro p wordMem
    exact included (List.mem_toFinset.mpr
      (List.mem_reverse.mp ((markedSamplePath_word_sublist member).subset wordMem)))
  have axisEqual : (axis (markedPathWord path)).val = markedChosenAxis corners fallback.val := by
    rw [equal]
    exact markedWordAxis_val fallback corners uses
  have counters := pilotMarkedSlabCounts_ticks left right corners subset fallback.val possible certain
    possiblePositive certainPositive
  have lowProfile := markedSamplePath_gates member corners copied false
  have highProfile := markedSamplePath_gates member corners copied true
  have smallCount : ordinaryPossibleSlabCount (axis (markedPathWord path)) .upper length
      ((possible : ℝ) / markedLabelScale) (markedPathWord path) ≤
      (path.2.gateLower.filter fun gate => gate ≤ possible).length := by
    rw [axisEqual, equal]
    change markedGateVector false path.2 = _ at lowProfile
    change path.2.gateLower = _ at lowProfile
    rw [lowProfile]
    exact counters.1
  have largeCount : (path.2.gateUpper.filter fun gate => gate < certain).length ≤
      ordinaryCertainSlabCount (axis (markedPathWord path)) .upper length
        ((certain : ℝ) / markedLabelScale) (markedPathWord path) := by
    rw [axisEqual, equal]
    change path.2.gateUpper = _ at highProfile
    rw [highProfile]
    exact counters.2
  have massNonnegative := markedRealPrincipalMass_nonneg (markedPathWord path)
    (markedWord_all_large (markedSamplePath_word_sublist member))
  obtain ⟨depth, weight⟩ := markedSamplePath_principal member
  have commonPositive : 0 < common := by
    have regime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
    rcases regime with same | same
    · dsimp [common]; rw [same, pilotRootPrimes73]; decide +kernel
    · dsimp [common]; rw [same, pilotRootPrimes79]; decide +kernel
  have commonNe : (common : ℝ) ≠ 0 := (Nat.cast_pos.mpr commonPositive).ne'
  have cancellation (count : ℕ) :
      (path.2.principal : ℝ) * count / (16 * (common : ℝ)) =
        ((count : ℝ) / 16) * markedRealPrincipalMass (markedPathWord path) := by
    change (path.2.principal : ℝ) * count / (16 * (common : ℝ)) =
      ((count : ℝ) / 16) * (((markedPathWord path).map rootPrimeDensity).prod)
    rw [weight]
    change (common : ℝ) * _ * (count : ℝ) / _ = _
    field_simp [commonNe]
  simp only [Function.comp_def]
  change price (markedPathWord path) ≤
    (((markedPathPrice possible certain path).positive : ℝ) - (markedPathPrice possible certain path).negative) /
      (16 * (common : ℝ))
  rw [markedPathPrice_signed, depth]
  by_cases even : (markedPathWord path).length % 2 = 0
  · simp only [price, ite_eq_left even, cancellation]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast smallCount) (by norm_num)) massNonnegative
  · simp only [price, ite_eq_right even, neg_div, cancellation]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast largeCount) (by norm_num)) massNonnegative)

#print axioms pilotMarkedAdmittedPrincipal_upper

end

end UnifiedSievePilot
