import PilotRosserCertificate
import OrdinaryRosser
import Mathlib.Tactic

namespace UnifiedSievePilot

theorem rootCorner_decomposition {primes : List ℕ} {prior : ℕ} {item : RootCorner}
    (member : item ∈ rootCorners primes prior) :
    ∃ before after, primes = before ++ item.prime :: after ∧
      item.lower = 3 * prior * rootPrimeProduct before * rootVolumeNumerator after *
        (item.prime - 2) ∧
      item.upper = 3 * prior * rootPrimeProduct before * rootVolumeNumerator after *
        (item.prime - 1) := by
  induction primes generalizing prior with
  | nil => simp [rootCorners] at member
  | cons p tail ih =>
    simp only [rootCorners, List.mem_cons] at member
    rcases member with rfl | inTail
    · refine ⟨[], tail, rfl, ?_, ?_⟩ <;> simp [rootPrimeProduct]
    · obtain ⟨before, after, split, lower, upper⟩ := ih inTail
      refine ⟨p :: before, after, congrArg (p :: ·) split, ?_, ?_⟩
      · rw [lower]
        simp only [rootPrimeProduct, List.map_cons, List.prod_cons]
        ac_rfl
      · rw [upper]
        simp only [rootPrimeProduct, List.map_cons, List.prod_cons]
        ac_rfl

structure RootWord where
  selected : List RootCorner
  omittedWeight : ℕ

/-- Enumerate every ordered subset before imposing the Rosser tests. -/
def rootWords : List RootCorner → List RootWord
  | [] => [⟨[], 1⟩]
  | item :: rest =>
    let words := rootWords rest
    words.map (fun word => ⟨word.selected, (item.prime - 1) * word.omittedWeight⟩) ++
      words.map (fun word => ⟨item :: word.selected, word.omittedWeight⟩)

theorem rootWord_weight_identity {rows : List RootCorner} {word : RootWord}
    (member : word ∈ rootWords rows) :
    word.omittedWeight * (word.selected.map fun item => item.prime - 1).prod =
      (rows.map fun item => item.prime - 1).prod := by
  induction rows generalizing word with
  | nil =>
    simp only [rootWords, List.mem_singleton] at member
    subst word
    rfl
  | cons item rest ih =>
    simp only [rootWords, List.mem_append, List.mem_map] at member
    rcases member with ⟨suffix, inSuffix, rfl⟩ | ⟨suffix, inSuffix, rfl⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [Nat.mul_assoc, ih inSuffix]
    · simp only [List.map_cons, List.prod_cons]
      rw [← ih inSuffix]
      ac_rfl

def rootWordPasses (denominator : ℕ) (upper : Bool) :
    ℕ → ℕ → List RootCorner → Bool
  | _, _, [] => true
  | position, total, item :: rest =>
    let label := rootCornerLabel upper item
    rootCornerPass denominator position total label &&
      rootWordPasses denominator upper (position + 1) (total + label) rest

def rootWordMass (denominator : ℕ) (upper : Bool) (parity length total : ℕ)
    (word : RootWord) : ℕ :=
  if (length + word.selected.length) % 2 = parity ∧
      rootWordPasses denominator upper (length + 1) total word.selected = true
  then word.omittedWeight else 0

private theorem sum_map_scale {type : Type} (constant : ℕ)
    (words : List type) (mass : type → ℕ) :
    (words.map fun word => constant * mass word).sum = constant * (words.map mass).sum := by
  induction words with
  | nil => simp
  | cons head tail ih => simp [ih, Nat.mul_add]

private theorem sum_map_zero_if {type : Type} (pass : Prop) [Decidable pass]
    (words : List type) (mass : type → ℕ) :
    (words.map fun word => if pass then mass word else 0).sum =
      if pass then (words.map mass).sum else 0 := by
  by_cases checked : pass
  · simp [checked]
  simp only [if_neg checked]
  induction words with
  | nil => rfl
  | cons head tail ih => simp [ih]

/-- The pruned scan equals the declarative sum over all subsets whose
descending words pass the corner test. -/
theorem rootScan_eq_word_sum (denominator : ℕ) (upper : Bool) (parity : ℕ)
    (rows : List RootCorner) (length total : ℕ) :
    rootScan denominator upper parity rows length total =
      ((rootWords rows).map (rootWordMass denominator upper parity length total)).sum := by
  induction rows generalizing length total with
  | nil => simp [rootScan, rootWords, rootWordMass, rootWordPasses]
  | cons item rest ih =>
    simp only [rootScan, rootWords, List.map_append, List.sum_append, List.map_map]
    let label := rootCornerLabel upper item
    have skip (word : RootWord) :
        rootWordMass denominator upper parity length total
            ⟨word.selected, (item.prime - 1) * word.omittedWeight⟩ =
          (item.prime - 1) * rootWordMass denominator upper parity length total word := by
      unfold rootWordMass
      split <;> simp_all
    have take (word : RootWord) :
        rootWordMass denominator upper parity length total
            ⟨item :: word.selected, word.omittedWeight⟩ =
          if rootCornerPass denominator (length + 1) total label then
            rootWordMass denominator upper parity (length + 1) (total + label) word
          else 0 := by
      have size : length + (word.selected.length + 1) = length + 1 + word.selected.length := by
        omega
      by_cases checked : rootCornerPass denominator (length + 1) total label = true
      · simp [rootWordMass, rootWordPasses, label, checked, size]
      · have failed := Bool.eq_false_of_not_eq_true checked
        simp [rootWordMass, rootWordPasses, label, failed]
    simp only [Function.comp_def, skip, take, sum_map_scale,
      sum_map_zero_if, ih, label]

private theorem scaled_root_test (denominator position total label : ℕ) :
    rootCornerPass denominator position total label = true ↔
      (OrdinaryParity.lower.tested position →
        (total : ℝ) + 3 * label < (19 : ℝ) * denominator / 40) := by
  have arithmetic :
      40 * (total + 3 * label) < 19 * denominator ↔
        (total : ℝ) + 3 * label < (19 : ℝ) * denominator / 40 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 40)]
    constructor
    · intro bound
      have realBound : (40 : ℝ) * ((total : ℝ) + 3 * label) < 19 * denominator := by
        exact_mod_cast bound
      linarith
    · intro bound
      have realBound : (40 : ℝ) * ((total : ℝ) + 3 * label) < 19 * denominator := by
        linarith
      exact_mod_cast realBound
  by_cases even : position % 2 = 0
  · have odd : position % 2 ≠ 1 := by omega
    simp [rootCornerPass, OrdinaryParity.tested, even, odd, arithmetic]
  · have odd : position % 2 = 1 := by omega
    simp [rootCornerPass, OrdinaryParity.tested, even, odd]

/-- The integer test uses the actual strict lower Rosser predicate after
scaling its level and labels by the same common denominator. -/
theorem rootWordPasses_iff_ordinaryRosser (denominator : ℕ) (upper : Bool)
    (label : ℕ → ℝ) (word : List RootCorner)
    (labelMatches : ∀ item ∈ word, label item.prime = (rootCornerLabel upper item : ℝ))
    (position total : ℕ) :
    rootWordPasses denominator upper position total word = true ↔
      ordinaryRosserPassesFrom .lower label ((19 : ℝ) * denominator / 40) position
        (total : ℝ) (word.map RootCorner.prime) := by
  induction word generalizing position total with
  | nil => simp [rootWordPasses, ordinaryRosserPassesFrom]
  | cons head tail ih =>
    have aligned := labelMatches head (by simp)
    have alignedTail : ∀ item ∈ tail, label item.prime = (rootCornerLabel upper item : ℝ) :=
      fun item member => labelMatches item (List.mem_cons_of_mem _ member)
    simp only [rootWordPasses, Bool.and_eq_true, ordinaryRosserPassesFrom, List.map_cons,
      scaled_root_test, ih alignedTail, aligned, Nat.cast_add]

#print axioms rootScan_eq_word_sum
#print axioms rootWord_weight_identity
#print axioms rootCorner_decomposition
#print axioms rootWordPasses_iff_ordinaryRosser

end UnifiedSievePilot
