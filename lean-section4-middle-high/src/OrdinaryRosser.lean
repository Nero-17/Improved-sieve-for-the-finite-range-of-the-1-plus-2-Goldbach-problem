import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace UnifiedSievePilot

open scoped BigOperators

inductive OrdinaryParity
  | lower
  | upper
  deriving DecidableEq

def OrdinaryParity.tested (parity : OrdinaryParity) (position : ℕ) : Prop :=
  match parity with
  | .lower => position % 2 = 0
  | .upper => position % 2 = 1

/-- The actual Rosser test on decreasing labels, using positions numbered from 1. -/
def ordinaryRosserPassesFrom (parity : OrdinaryParity) (label : ℕ → ℝ) (level : ℝ) :
    ℕ → ℝ → List ℕ → Prop
  | _, _, [] => True
  | position, preceding, p :: tail =>
      (parity.tested position → preceding + 3 * label p < level) ∧
        ordinaryRosserPassesFrom parity label level (position + 1) (preceding + label p) tail

def ordinaryRosserPasses (parity : OrdinaryParity) (label : ℕ → ℝ) (level : ℝ)
    (divisor : List ℕ) : Prop :=
  ordinaryRosserPassesFrom parity label level 1 0 divisor

theorem ordinaryRosserPassesFrom_mono (parity : OrdinaryParity) {small large : ℕ → ℝ}
    {lowLevel highLevel : ℝ} (levelOrder : lowLevel ≤ highLevel) (divisor : List ℕ) :
    (∀ p ∈ divisor, small p ≤ large p) →
    ∀ (position : ℕ) {smallSum largeSum : ℝ}, smallSum ≤ largeSum →
      ordinaryRosserPassesFrom parity large lowLevel position largeSum divisor →
      ordinaryRosserPassesFrom parity small highLevel position smallSum divisor := by
  induction divisor with
  | nil => simp [ordinaryRosserPassesFrom]
  | cons p tail ih =>
    intro labelOrder position smallSum largeSum prefixOrder passes
    have headOrder := labelOrder p (by simp)
    change (parity.tested position → largeSum + 3 * large p < lowLevel) ∧
      ordinaryRosserPassesFrom parity large lowLevel (position + 1) (largeSum + large p) tail at passes
    change (parity.tested position → smallSum + 3 * small p < highLevel) ∧
      ordinaryRosserPassesFrom parity small highLevel (position + 1) (smallSum + small p) tail
    exact ⟨fun test =>
      ((add_le_add prefixOrder (mul_le_mul_of_nonneg_left headOrder
        (by norm_num))).trans_lt (passes.1 test)).trans_le levelOrder,
      ih (fun q member => labelOrder q (List.mem_cons_of_mem _ member))
        (position + 1) (add_le_add prefixOrder headOrder) passes.2⟩

theorem ordinaryRosserPasses_mono (parity : OrdinaryParity) {small large : ℕ → ℝ}
    {lowLevel highLevel : ℝ} (levelOrder : lowLevel ≤ highLevel) {divisor : List ℕ}
    (labelOrder : ∀ p ∈ divisor, small p ≤ large p)
    (passes : ordinaryRosserPasses parity large lowLevel divisor) :
    ordinaryRosserPasses parity small highLevel divisor :=
  ordinaryRosserPassesFrom_mono parity levelOrder divisor labelOrder 1 le_rfl passes

theorem ordinaryRosserPassesFrom_scale_iff (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level scale : ℝ) (positive : 0 < scale) (divisor : List ℕ) :
    ∀ (position : ℕ) (preceding : ℝ),
      ordinaryRosserPassesFrom parity (fun p => scale * label p)
        (scale * level) position (scale * preceding) divisor ↔
      ordinaryRosserPassesFrom parity label level position preceding divisor := by
  induction divisor with
  | nil => simp [ordinaryRosserPassesFrom]
  | cons p tail ih =>
    intro position preceding
    simp only [ordinaryRosserPassesFrom]
    rw [← mul_add, ih]
    have testedIdentity :
        scale * preceding + 3 * (scale * label p) = scale * (preceding + 3 * label p) := by
      ring
    rw [testedIdentity, mul_lt_mul_iff_of_pos_left positive]

/-- Dividing every label and the budget by the same positive log length does
not modify the physical pass/fail test, including equality at the boundary. -/
theorem ordinaryRosserPasses_normalized_iff (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level length : ℝ) (positive : 0 < length) (divisor : List ℕ) :
    ordinaryRosserPasses parity (fun p => label p / length) (level / length) divisor ↔
      ordinaryRosserPasses parity label level divisor := by
  simpa only [ordinaryRosserPasses, div_eq_inv_mul, mul_zero] using
    ordinaryRosserPassesFrom_scale_iff parity label level length⁻¹ (inv_pos.mpr positive) divisor 1 0

noncomputable section

/-- The principal product over odd primes strictly below the stated endpoint. -/
def ordinaryPrimeVolumeBefore (endpoint : ℝ) : ℝ := by
  classical
  let oddPrimes := (Finset.range (⌈endpoint⌉₊ + 1)).filter
    (fun prime : ℕ => 2 < prime ∧ prime.Prime ∧ (prime : ℝ) < endpoint)
  exact oddPrimes.prod (fun prime => 1 - 1 / ((prime : ℝ) - 1))

/-- The manuscript's normalized real label, including its moving cutoff. -/
def ordinaryPhysicalLabel (length : ℝ) (sample : ℕ → ℝ) (p : ℕ) : ℝ :=
  ((3 / 32 : ℝ) * length * ordinaryPrimeVolumeBefore (Real.exp ((3 / 32 : ℝ) * length))) /
    (ordinaryPrimeVolumeBefore p * (1 - sample p / ((p : ℝ) - 1)))

def ordinaryUnmarkedLevel (length : ℝ) : ℝ :=
  (19 / 40 : ℝ) * length

def ordinaryMarkedLevel (length : ℝ) (mark : ℕ) : ℝ :=
  ordinaryUnmarkedLevel length - Real.log (mark : ℝ)

/-- Directed marked thresholds for one real logarithmic cell and one prime
band. Uses the lower mark at the right length and conversely. -/
theorem ordinaryMarkedLevel_normalized_between {left right length : ℝ}
    {first last mark : ℕ} (leftPositive : 0 < left)
    (lengthLower : left ≤ length) (lengthUpper : length ≤ right)
    (firstPrimePositive : 0 < first) (markLower : first ≤ mark) (markUpper : mark ≤ last) :
    (19 / 40 : ℝ) - Real.log (last : ℝ) / left ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ (19 / 40 : ℝ) - Real.log (first : ℝ) / right := by
  have lengthPositive := leftPositive.trans_le lengthLower
  have markPositive := firstPrimePositive.trans_le markLower
  have logLower := Real.log_le_log (Nat.cast_pos.mpr firstPrimePositive)
    (show (first : ℝ) ≤ mark by exact_mod_cast markLower)
  have logUpper := Real.log_le_log (Nat.cast_pos.mpr markPositive)
    (show (mark : ℝ) ≤ last by exact_mod_cast markUpper)
  have firstLog : 0 ≤ Real.log (first : ℝ) :=
    Real.log_nonneg (by exact_mod_cast firstPrimePositive)
  have markLog := firstLog.trans logLower
  have ratioLower := (div_le_div_of_nonneg_left firstLog lengthPositive lengthUpper).trans
    (div_le_div_of_nonneg_right logLower lengthPositive.le)
  have ratioUpper := (div_le_div_of_nonneg_left markLog leftPositive lengthLower).trans
    (div_le_div_of_nonneg_right logUpper leftPositive.le)
  have level_eq : ordinaryMarkedLevel length mark / length =
      (19 / 40 : ℝ) - Real.log (mark : ℝ) / length := by
    unfold ordinaryMarkedLevel ordinaryUnmarkedLevel
    rw [sub_div, mul_div_cancel_right₀ _ lengthPositive.ne']
  rw [level_eq]
  exact ⟨sub_le_sub_left ratioUpper _, sub_le_sub_left ratioLower _⟩

theorem ordinaryPrimeVolumeBefore_pos (endpoint : ℝ) : 0 < ordinaryPrimeVolumeBefore endpoint := by
  classical
  unfold ordinaryPrimeVolumeBefore
  apply Finset.prod_pos
  intro p member
  have primeLower : (2 : ℝ) < p := by
    exact_mod_cast (Finset.mem_filter.mp member).2.1
  have denominatorPositive : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact sub_pos.mpr ((div_lt_one denominatorPositive).mpr (by linarith))

/-- Exact endpoint labels for one coordinate of the random Rosser sieve. -/
theorem ordinaryPhysicalLabel_between {length : ℝ} {sample : ℕ → ℝ} {p : ℕ}
    (lengthNonnegative : 0 ≤ length) (primeAboveTwo : 2 < p)
    (sampleLower : 0 ≤ sample p) (sampleUpper : sample p ≤ 1) :
    let numerator := (3 / 32 : ℝ) * length *
      ordinaryPrimeVolumeBefore (Real.exp ((3 / 32 : ℝ) * length))
    numerator / ordinaryPrimeVolumeBefore p ≤ ordinaryPhysicalLabel length sample p ∧
      ordinaryPhysicalLabel length sample p ≤
        numerator / (ordinaryPrimeVolumeBefore p * (1 - 1 / ((p : ℝ) - 1))) := by
  dsimp only [ordinaryPhysicalLabel]
  have primeLower : (2 : ℝ) < p := by exact_mod_cast primeAboveTwo
  have localPositive : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have volumePositive := ordinaryPrimeVolumeBefore_pos (p : ℝ)
  have numeratorNonnegative : 0 ≤ (3 / 32 : ℝ) * length *
      ordinaryPrimeVolumeBefore (Real.exp ((3 / 32 : ℝ) * length)) :=
    mul_nonneg (mul_nonneg (by norm_num) lengthNonnegative) (ordinaryPrimeVolumeBefore_pos _).le
  have localLower : 0 < 1 - 1 / ((p : ℝ) - 1) :=
    sub_pos.mpr ((div_lt_one localPositive).mpr (by linarith))
  have factorLower : 1 - 1 / ((p : ℝ) - 1) ≤ 1 - sample p / ((p : ℝ) - 1) :=
    sub_le_sub_left (div_le_div_of_nonneg_right sampleUpper localPositive.le) _
  have factorUpper : 1 - sample p / ((p : ℝ) - 1) ≤ 1 :=
    sub_le_self _ (div_nonneg sampleLower localPositive.le)
  constructor
  · apply div_le_div_of_nonneg_left numeratorNonnegative
      (mul_pos volumePositive (localLower.trans_le factorLower))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left factorUpper volumePositive.le
  · exact div_le_div_of_nonneg_left numeratorNonnegative (mul_pos volumePositive localLower)
      (mul_le_mul_of_nonneg_left factorLower volumePositive.le)

/-- The possible divisors in the real polynomial are exactly the decreasing
enumerations of subsets of the true sifted primes. -/
def ordinaryPhysicalDivisors (length : ℝ) : Finset (List ℕ) := by
  classical
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  exact ((Finset.range (⌊cutoff⌋₊ + 1)).filter
    (fun p : ℕ => 7 < p ∧ p.Prime)).powerset.image (fun subset => subset.sort (· ≥ ·))

/-- Every coordinate of an actual Rosser divisor is a prime above the exact head. -/
theorem ordinaryPhysicalDivisors_prime {length : ℝ} {divisor : List ℕ}
    (selected : divisor ∈ ordinaryPhysicalDivisors length) {p : ℕ} (member : p ∈ divisor) :
    7 < p ∧ p.Prime := by
  classical
  unfold ordinaryPhysicalDivisors at selected
  obtain ⟨subset, admissible, rfl⟩ := Finset.mem_image.mp selected
  have inSubset := (Finset.mem_sort _).mp member
  exact (Finset.mem_filter.mp (Finset.mem_powerset.mp admissible inSubset)).2

/-- Signed Rosser sum. The nonnegative density can be either the actual
divisibility indicator or the fully active principal product for one tuple. -/
def ordinaryRosserSum (divisors : Finset (List ℕ)) (mass : List ℕ → ℝ)
    (accepted : List ℕ → Prop) : ℝ := by
  classical
  exact ∑ divisor ∈ divisors,
    if accepted divisor then
      (if divisor.length % 2 = 0 then mass divisor else -mass divisor)
    else 0

/-- Lower and upper enclosures select opposite label endpoints for the two
Möbius signs. The enclosing predicates are allowed to come from supplied
cell labels, including separate boxes for the last tested prime. -/
theorem ordinaryRosserSum_between (divisors : Finset (List ℕ)) {mass : List ℕ → ℝ}
    (massNonnegative : ∀ divisor ∈ divisors, 0 ≤ mass divisor)
    {certain actual possible : List ℕ → Prop}
    (certainActual : ∀ divisor ∈ divisors, certain divisor → actual divisor)
    (actualPossible : ∀ divisor ∈ divisors, actual divisor → possible divisor) :
    ordinaryRosserSum divisors mass
        (fun divisor => if divisor.length % 2 = 0 then certain divisor else possible divisor) ≤
      ordinaryRosserSum divisors mass actual ∧
    ordinaryRosserSum divisors mass actual ≤
      ordinaryRosserSum divisors mass
        (fun divisor => if divisor.length % 2 = 0 then possible divisor else certain divisor) := by
  classical
  constructor
  · unfold ordinaryRosserSum
    apply Finset.sum_le_sum
    intro divisor member
    by_cases evenLength : divisor.length % 2 = 0
    · by_cases retained : certain divisor
      · simp [evenLength, retained, certainActual divisor member retained]
      · by_cases current : actual divisor
        · simpa [evenLength, retained, current] using massNonnegative divisor member
        · simp [evenLength, retained, current]
    · by_cases current : actual divisor
      · simp [evenLength, current, actualPossible divisor member current]
      · by_cases mayRetain : possible divisor
        · simpa [evenLength, current, mayRetain] using neg_nonpos.mpr (massNonnegative divisor member)
        · simp [evenLength, current, mayRetain]
  · unfold ordinaryRosserSum
    apply Finset.sum_le_sum
    intro divisor member
    by_cases evenLength : divisor.length % 2 = 0
    · by_cases current : actual divisor
      · simp [evenLength, current, actualPossible divisor member current]
      · by_cases mayRetain : possible divisor
        · simpa [evenLength, current, mayRetain] using massNonnegative divisor member
        · simp [evenLength, current, mayRetain]
    · by_cases retained : certain divisor
      · simp [evenLength, retained, certainActual divisor member retained]
      · by_cases current : actual divisor
        · simpa [evenLength, retained, current] using neg_nonpos.mpr (massNonnegative divisor member)
        · simp [evenLength, retained, current]

/-- A common pointwise enclosure for the actual ordinary Rosser branch,
for both parities and either the unmarked or the marked level. -/
theorem ordinaryPhysicalRosserSum_between {length actualLevel lowLevel highLevel : ℝ}
    (parity : OrdinaryParity) (sample lowerLabels upperLabels : ℕ → ℝ) (mass : List ℕ → ℝ)
    (massNonnegative : ∀ divisor ∈ ordinaryPhysicalDivisors length, 0 ≤ mass divisor)
    (labelsLower : ∀ p, 7 < p → p.Prime → lowerLabels p ≤ ordinaryPhysicalLabel length sample p)
    (labelsUpper : ∀ p, 7 < p → p.Prime → ordinaryPhysicalLabel length sample p ≤ upperLabels p)
    (levelLower : lowLevel ≤ actualLevel) (levelUpper : actualLevel ≤ highLevel) :
    let certain := ordinaryRosserPasses parity upperLabels lowLevel
    let possible := ordinaryRosserPasses parity lowerLabels highLevel
    let actual := ordinaryRosserPasses parity (ordinaryPhysicalLabel length sample) actualLevel
    ordinaryRosserSum (ordinaryPhysicalDivisors length) mass
        (fun divisor => if divisor.length % 2 = 0 then certain divisor else possible divisor) ≤
      ordinaryRosserSum (ordinaryPhysicalDivisors length) mass actual ∧
    ordinaryRosserSum (ordinaryPhysicalDivisors length) mass actual ≤
      ordinaryRosserSum (ordinaryPhysicalDivisors length) mass
        (fun divisor => if divisor.length % 2 = 0 then possible divisor else certain divisor) := by
  apply ordinaryRosserSum_between _ massNonnegative
  · intro divisor selected
    apply ordinaryRosserPasses_mono parity levelLower
    intro p member
    rcases ordinaryPhysicalDivisors_prime selected member with ⟨large, prime⟩
    exact labelsUpper p large prime
  · intro divisor selected
    apply ordinaryRosserPasses_mono parity levelUpper
    intro p member
    rcases ordinaryPhysicalDivisors_prime selected member with ⟨large, prime⟩
    exact labelsLower p large prime

#print axioms ordinaryPhysicalRosserSum_between

end

end UnifiedSievePilot
