import PilotRosserCertificateSound

namespace UnifiedSievePilot

noncomputable section

theorem rootWord_selected_subset {rows : List RootCorner} {word : RootWord}
    (member : word ∈ rootWords rows) :
    ∀ item ∈ word.selected, item ∈ rows := by
  induction rows generalizing word with
  | nil =>
    simp only [rootWords, List.mem_singleton] at member
    subst word
    simp
  | cons head tail ih =>
    simp only [rootWords, List.mem_append, List.mem_map] at member
    rcases member with ⟨suffix, inSuffix, rfl⟩ | ⟨suffix, inSuffix, rfl⟩
    · exact fun item hin => List.mem_cons_of_mem _ (ih inSuffix item hin)
    · intro item hin
      change item ∈ head :: suffix.selected at hin
      rcases List.mem_cons.mp hin with rfl | hin
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih inSuffix item hin)

private theorem rootCornerPass_imp {denominator position total corner : ℕ}
    {preceding actual : ℝ} (precedingBound : preceding ≤ (total : ℝ))
    (value : actual ≤ (corner : ℝ))
    (passes : rootCornerPass denominator position total corner = true)
    (tested : OrdinaryParity.lower.tested position) :
    preceding + 3 * actual < (19 : ℝ) * denominator / 40 := by
  change position % 2 = 0 at tested
  have notOdd : position % 2 ≠ 1 := by omega
  have integerBound : 40 * (total + 3 * corner) < 19 * denominator := by
    simpa [rootCornerPass, notOdd] using passes
  have realBound : (40 : ℝ) * ((total : ℝ) + 3 * corner) < 19 * denominator := by
    exact_mod_cast integerBound
  linarith

theorem rootWordPasses_upper_implies {denominator : ℕ} {label : ℕ → ℝ}
    {word : List RootCorner} (value : ∀ item ∈ word, label item.prime ≤ (item.upper : ℝ))
    {position total : ℕ} {preceding : ℝ} (precedingBound : preceding ≤ (total : ℝ))
    (passes : rootWordPasses denominator true position total word = true) :
    ordinaryRosserPassesFrom .lower label ((19 : ℝ) * denominator / 40)
      position preceding (word.map RootCorner.prime) := by
  induction word generalizing position total preceding with
  | nil => simp [ordinaryRosserPassesFrom]
  | cons head tail ih =>
    have headValue := value head (by simp)
    have tailValue (item : RootCorner) (member : item ∈ tail) :
        label item.prime ≤ (item.upper : ℝ) := value item (List.mem_cons_of_mem _ member)
    simp only [rootWordPasses, rootCornerLabel, if_true, Bool.and_eq_true] at passes
    simp only [List.map_cons, ordinaryRosserPassesFrom]
    refine ⟨rootCornerPass_imp precedingBound headValue passes.1, ?_⟩
    exact ih tailValue (by exact_mod_cast add_le_add precedingBound headValue) passes.2

theorem rootWordPasses_lower_of_actual {denominator : ℕ} {label : ℕ → ℝ}
    {word : List RootCorner} (value : ∀ item ∈ word, (item.lower : ℝ) ≤ label item.prime)
    {position total : ℕ} {preceding : ℝ} (precedingBound : (total : ℝ) ≤ preceding)
    (passes : ordinaryRosserPassesFrom .lower label ((19 : ℝ) * denominator / 40)
      position preceding (word.map RootCorner.prime)) :
    rootWordPasses denominator false position total word = true := by
  induction word generalizing position total preceding with
  | nil => rfl
  | cons head tail ih =>
    have headValue := value head (by simp)
    have tailValue (item : RootCorner) (member : item ∈ tail) :
        (item.lower : ℝ) ≤ label item.prime := value item (List.mem_cons_of_mem _ member)
    simp only [List.map_cons, ordinaryRosserPassesFrom] at passes
    simp only [rootWordPasses, rootCornerLabel, if_false, Bool.and_eq_true]
    refine ⟨?_, ih tailValue (by exact_mod_cast add_le_add precedingBound headValue) passes.2⟩
    by_cases tested : position % 2 = 0
    · have comparison := passes.1 tested
      have comparison' : (40 : ℝ) * ((total : ℝ) + 3 * head.lower) < 19 * denominator := by
        linarith
      have converted : 40 * (total + 3 * head.lower) < 19 * denominator := by
        exact_mod_cast comparison'
      simp [rootCornerPass, converted]
    · have odd : position % 2 = 1 := by omega
      simp [rootCornerPass, odd]

def rootActualWordMass (denominator : ℕ) (label : ℕ → ℝ) (word : RootWord) : ℝ := by
  classical
  exact if ordinaryRosserPasses .lower label ((19 : ℝ) * denominator / 40)
      (word.selected.map RootCorner.prime) then
    (if word.selected.length % 2 = 0 then (word.omittedWeight : ℝ) else -(word.omittedWeight : ℝ))
  else 0

private theorem rootListSum_mono {type : Type} (words : List type) (left right : type → ℝ)
    (comparison : ∀ word ∈ words, left word ≤ right word) :
    (words.map left).sum ≤ (words.map right).sum := by
  induction words with
  | nil => simp
  | cons head tail ih =>
    have headBound := comparison head (by simp)
    have tailBound := ih (fun word mem => comparison word (List.mem_cons_of_mem _ mem))
    simpa only [List.map_cons, List.sum_cons] using add_le_add headBound tailBound

private theorem rootCast_difference {type : Type} (words : List type) (left right : type → ℕ) :
    ((words.map left).sum : ℝ) - (words.map right).sum =
      (words.map fun word => (left word : ℝ) - right word).sum := by
  induction words with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ← ih]
    ring

/-- Integer corner checks give a genuine lower bound for the signed real
Rosser sum at every interior label vector, with the correct parity. -/
theorem rootEndpoint_difference_le_realRosser (denominator : ℕ) (rows : List RootCorner)
    (label : ℕ → ℝ)
    (low : ∀ item ∈ rows, (item.lower : ℝ) ≤ label item.prime)
    (high : ∀ item ∈ rows, label item.prime ≤ (item.upper : ℝ)) :
    (rootScan denominator true 0 rows 0 0 : ℝ) - (rootScan denominator false 1 rows 0 0 : ℝ) ≤
      ((rootWords rows).map (rootActualWordMass denominator label)).sum := by
  classical
  rw [rootScan_eq_word_sum, rootScan_eq_word_sum, rootCast_difference]
  apply rootListSum_mono
  intro word member
  have lo (item : RootCorner) (mem : item ∈ word.selected) :
      (item.lower : ℝ) ≤ label item.prime := low item (rootWord_selected_subset member item mem)
  have hi (item : RootCorner) (mem : item ∈ word.selected) :
      label item.prime ≤ (item.upper : ℝ) := high item (rootWord_selected_subset member item mem)
  have weightNonnegative : (0 : ℝ) ≤ word.omittedWeight := Nat.cast_nonneg _
  by_cases even : word.selected.length % 2 = 0
  · have notOdd : word.selected.length % 2 ≠ 1 := by omega
    by_cases certain : rootWordPasses denominator true 1 0 word.selected = true
    · have actual : ordinaryRosserPasses .lower label ((19 : ℝ) * denominator / 40)
          (word.selected.map RootCorner.prime) := by
        simpa [ordinaryRosserPasses] using
          (rootWordPasses_upper_implies hi (show (0 : ℝ) ≤ (0 : ℕ) by norm_num) certain)
      simp [rootWordMass, rootActualWordMass, even, notOdd, certain, actual]
    · by_cases actual : ordinaryRosserPasses .lower label ((19 : ℝ) * denominator / 40)
          (word.selected.map RootCorner.prime)
      · simpa [rootWordMass, rootActualWordMass, even, notOdd, certain, actual] using weightNonnegative
      · simp [rootWordMass, rootActualWordMass, even, notOdd, certain, actual]
  · have odd : word.selected.length % 2 = 1 := by omega
    by_cases actual : ordinaryRosserPasses .lower label ((19 : ℝ) * denominator / 40)
        (word.selected.map RootCorner.prime)
    · have possible : rootWordPasses denominator false 1 0 word.selected = true :=
        rootWordPasses_lower_of_actual lo (show ((0 : ℕ) : ℝ) ≤ 0 by norm_num) actual
      simp [rootWordMass, rootActualWordMass, even, odd, actual, possible]
    · by_cases possible : rootWordPasses denominator false 1 0 word.selected = true
      · simpa [rootWordMass, rootActualWordMass, even, odd, actual, possible] using neg_nonpos.mpr weightNonnegative
      · simp [rootWordMass, rootActualWordMass, even, odd, actual, possible]

/-- The normalized real principal has denominator equal to the numerator of
the tail Euler product. The exact head cancels from this quotient. -/
def rootNormalizedPrincipal (cap : ℕ) (label : ℕ → ℝ) : ℝ :=
  let primes := rootPrimes cap
  ((rootWords (rootCorners primes 1).reverse).map
    (rootActualWordMass (32 * rootPrimeProduct primes) label)).sum /
      (rootVolumeNumerator primes : ℝ)

theorem pilotRootDensity_le_realRosser {cap : ℕ} (regime : cap = 73 ∨ cap = 79)
    (label : ℕ → ℝ)
    (low : ∀ item ∈ rootCorners (rootPrimes cap) 1, (item.lower : ℝ) ≤ label item.prime)
    (high : ∀ item ∈ rootCorners (rootPrimes cap) 1, label item.prime ≤ (item.upper : ℝ)) :
    (999789 : ℝ) / 1000000 < rootNormalizedPrincipal cap label := by
  have volumePositive : 0 < rootVolumeNumerator (rootPrimes cap) := by
    rcases regime with rfl | rfl
    · rw [pilotRootPrimes73]; decide +kernel
    · rw [pilotRootPrimes79]; decide +kernel
  have volumePositiveReal : (0 : ℝ) < (rootVolumeNumerator (rootPrimes cap) : ℝ) :=
    Nat.cast_pos.mpr volumePositive
  have numerical := pilotRootDensityArithmetic regime
  have ordered : rootEndpointMass (rootPrimes cap) false 1 ≤
      rootEndpointMass (rootPrimes cap) true 0 := by
    by_contra! bad
    have zero : rootLowerNumerator (rootPrimes cap) = 0 :=
      Nat.sub_eq_zero_of_le bad.le
    rw [zero, Nat.mul_zero] at numerical
    omega
  have castNumerical :
      (999789 : ℝ) * rootVolumeNumerator (rootPrimes cap) <
        1000000 * rootLowerNumerator (rootPrimes cap) := by exact_mod_cast numerical
  have cut : (999789 : ℝ) / 1000000 <
      (rootLowerNumerator (rootPrimes cap) : ℝ) / rootVolumeNumerator (rootPrimes cap) := by
    apply (lt_div_iff₀ volumePositiveReal).mpr
    nlinarith only [castNumerical]
  apply cut.trans_le
  unfold rootLowerNumerator at *
  rw [Nat.cast_sub ordered]
  unfold rootNormalizedPrincipal
  apply div_le_div_of_nonneg_right _ volumePositiveReal.le
  exact rootEndpoint_difference_le_realRosser _ _ label
    (fun item whereItem => low item (List.mem_reverse.mp whereItem))
    (fun item whereItem => high item (List.mem_reverse.mp whereItem))

#print axioms rootEndpoint_difference_le_realRosser
#print axioms pilotRootDensity_le_realRosser

end

end UnifiedSievePilot
