import OrdinaryRosser
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import OrdinaryPrefix

namespace UnifiedSievePilot

open scoped BigOperators Classical

/-- The actual high marked Selberg radius in the unified manuscript. -/
noncomputable def ordinaryMarkedSquareRadius (length : ℝ) (mark : ℕ) : ℝ :=
  (146 / 100 : ℝ) * Real.exp (length / 4) / Real.sqrt (length * (mark : ℝ))

private theorem ordinaryMarkedExpBound :
    Real.exp ((19 / 160 : ℝ) * (4667 / 100)) ≤ 256 := by
  have series := Real.exp_bound' (x := (88673 / 128000 : ℝ)) (n := 7)
    (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have bound : Real.exp (88673 / 128000) ≤ (2 : ℝ) := by linarith only [series]
  calc
    _ = Real.exp (88673 / 128000) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    _ ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le bound 8
    _ = _ := by norm_num

/-- The actual high marked radius on this entire closed cell is below 55. -/
theorem ordinaryPilot_highSquareRadius {length : ℝ} {mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (high : Real.exp ((21 / 80 : ℝ) * length) < (mark : ℝ)) :
    ordinaryMarkedSquareRadius length mark < 55 := by
  have lengthPositive : 0 < length := (by norm_num : (0 : ℝ) < 4643 / 100).trans_le left
  have sqrtPositive : 0 < Real.sqrt length := Real.sqrt_pos.2 lengthPositive
  have denominator :
      Real.sqrt (length * Real.exp ((21 / 80 : ℝ) * length)) ≤ Real.sqrt (length * (mark : ℝ)) ∧
        0 < Real.sqrt (length * Real.exp ((21 / 80 : ℝ) * length)) := by
    exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left high.le lengthPositive.le),
      Real.sqrt_pos.2 (mul_pos lengthPositive (Real.exp_pos _))⟩
  have sqrtExp : Real.sqrt (Real.exp ((21 / 80 : ℝ) * length)) =
      Real.exp (((21 / 80 : ℝ) * length) / 2) := by
    have powEq : Real.exp ((21 / 80 : ℝ) * length) =
        Real.exp (((21 / 80 : ℝ) * length) / 2) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [powEq, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)]
  have actualExp : Real.exp ((19 / 160 : ℝ) * length) ≤ 256 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left right (by norm_num))).trans ordinaryMarkedExpBound
  have sqrtLower : (681 / 100 : ℝ) ≤ Real.sqrt length := by
    apply (Real.le_sqrt (by norm_num) lengthPositive.le).mpr
    nlinarith only [left]
  unfold ordinaryMarkedSquareRadius
  calc
    _ ≤ (146 / 100 : ℝ) * Real.exp (length / 4) /
        Real.sqrt (length * Real.exp ((21 / 80 : ℝ) * length)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        denominator.2 denominator.1
    _ = (146 / 100 : ℝ) * Real.exp ((19 / 160 : ℝ) * length) / Real.sqrt length := by
      rw [Real.sqrt_mul lengthPositive.le, sqrtExp,
        show length / 4 = (19 / 160 : ℝ) * length + ((21 / 80 : ℝ) * length) / 2 by ring,
        Real.exp_add]
      field_simp [sqrtPositive.ne', (Real.exp_pos _).ne']
    _ ≤ (146 / 100 : ℝ) * 256 / (681 / 100) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left actualExp (by norm_num)) sqrtPositive.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) sqrtLower)
    _ < _ := by norm_num

theorem ordinaryPilot_highSquareRadius_gt_one {length : ℝ} {mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ Real.exp ((65 / 192 : ℝ) * length)) :
    1 < ordinaryMarkedSquareRadius length mark := by
  have lengthPositive : 0 < length := (by norm_num : (0 : ℝ) < 4643 / 100).trans_le left
  have rootPositive := Real.sqrt_pos.2 lengthPositive
  have rootUpper : Real.sqrt length ≤ 7 := by
    have lengthUpper : length ≤ 7 ^ (2 : ℕ) := by linarith only [right]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7)] using Real.sqrt_le_sqrt lengthUpper
  have denominatorPositive : 0 < Real.sqrt (length * (mark : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos lengthPositive (Nat.cast_pos.mpr markPositive))
  have denominatorOrder : Real.sqrt (length * (mark : ℝ)) ≤ Real.sqrt (length * Real.exp ((65 / 192 : ℝ) * length)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left markUpper lengthPositive.le)
  have squareExp : Real.exp ((65 / 192 : ℝ) * length) = (Real.exp ((65 / 384 : ℝ) * length)) ^ (2 : ℕ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have exponentLower : (3 : ℝ) ≤ (31 / 384 : ℝ) * length := by linarith only [left]
  have expThree : (17 / 2 : ℝ) ≤ Real.exp 3 := by
    have series := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    exact series
  have expLower := expThree.trans (Real.exp_le_exp.mpr exponentLower)
  unfold ordinaryMarkedSquareRadius
  calc
    1 < (146 / 100 : ℝ) * (17 / 2) / 7 := by norm_num
    _ ≤ (146 / 100 : ℝ) * Real.exp ((31 / 384 : ℝ) * length) / Real.sqrt length :=
      (div_le_div_of_nonneg_left (by norm_num) rootPositive rootUpper).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left expLower (by norm_num)) rootPositive.le)
    _ = (146 / 100 : ℝ) * Real.exp (length / 4) /
        Real.sqrt (length * Real.exp ((65 / 192 : ℝ) * length)) := by
      rw [Real.sqrt_mul lengthPositive.le, squareExp, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _),
        show length / 4 = (31 / 384 : ℝ) * length + (65 / 384 : ℝ) * length by ring, Real.exp_add]
      field_simp [rootPositive.ne', (Real.exp_pos _).ne']
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      denominatorPositive denominatorOrder

/-- The local centered factor for the actual unit residue tested by the square. -/
noncomputable def ordinaryCentered (p : ℕ) (hit : Prop) : ℝ := by
  classical
  exact 1 - ((p : ℝ) - 1) * (if hit then 1 else 0)

theorem ordinaryCentered_sq (p : ℕ) (hit : Prop) :
    ordinaryCentered p hit ^ 2 = ((p : ℝ) - 2) - ((p : ℝ) - 3) * ordinaryCentered p hit := by
  classical
  by_cases holds : hit <;> simp [ordinaryCentered, holds] <;> ring

/-- The exact low-row upper square has radius below 55. The only composite
coprime to 30 below 55 is 49, which is not squarefree. -/
private theorem ordinarySquareSmallIndices_checked :
    ∀ index : Fin 55,
      0 < index.val → index.val.Coprime 30 → ¬ (49 ∣ index.val) →
      index.val = 1 ∨ (index.val.Prime ∧ 7 ≤ index.val) := by
  decide +kernel

theorem ordinarySquareSmallIndex {index : ℕ} {radius : ℝ}
    (radiusUpper : radius < 55) (inside : (index : ℝ) ≤ radius)
    (positive : 0 < index) (headCoprime : index.Coprime 30) (squarefree : Squarefree index) :
    index = 1 ∨ (index.Prime ∧ 7 ≤ index) := by
  have cap : index < 55 := by exact_mod_cast inside.trans_lt radiusUpper
  have avoids : ¬ (49 ∣ index) := by
    simpa only [show (7 : ℕ) * 7 = 49 by decide, pow_two] using
      (Nat.squarefree_iff_prime_squarefree.mp squarefree) 7 (by decide : Nat.Prime 7)
  exact ordinarySquareSmallIndices_checked ⟨index, cap⟩ positive headCoprime avoids

/-- The coefficient before normalization in the manuscript square for a prime index. -/
noncomputable def ordinarySquarePrimeWeight (radius : ℝ) (p : ℕ) : ℝ :=
  1 / ((p : ℝ) - 2) - 1 / radius

/-- The actual one-or-prime marked Selberg numerator, before division by the
square of the coefficient sum. The set of active prime generators is supplied
once their support has been identified by the verified radius. -/
noncomputable def ordinaryMarkedSquareNumerator (primes : Finset ℕ)
    (radius : ℝ) (hit : ℕ → Prop) : ℝ :=
  ((1 - 1 / radius) + (∑ p ∈ primes, ordinarySquarePrimeWeight radius p * ordinaryCentered p (hit p))) ^ 2

/-- Exact quadratic expansion in the local centered basis. It includes all
ordered off-diagonal pairs and resolves each diagonal into degree at most one. -/
theorem ordinaryMarkedSquareNumerator_expansion (primes : Finset ℕ)
    (radius : ℝ) (hit : ℕ → Prop) :
    ordinaryMarkedSquareNumerator primes radius hit =
      let constant := 1 - 1 / radius
      let weight := ordinarySquarePrimeWeight radius
      let centered := fun p => ordinaryCentered p (hit p)
      constant ^ 2 + 2 * constant * (∑ p ∈ primes, weight p * centered p) +
        ∑ p ∈ primes, ∑ q ∈ primes,
          if p = q then weight p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p)
          else (weight p * centered p) * (weight q * centered q) := by
  dsimp only [ordinaryMarkedSquareNumerator]
  let weights := ordinarySquarePrimeWeight radius
  let centered := fun p => ordinaryCentered p (hit p)
  let terms := fun p => weights p * centered p
  have expand : (∑ p ∈ primes, terms p) ^ 2 =
      ∑ p ∈ primes, ∑ q ∈ primes,
        if p = q then weights p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p)
        else terms p * terms q := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases same : p = q
    · subst q
      rw [if_pos rfl]
      dsimp only [terms]
      calc
        (weights p * centered p) * (weights p * centered p) =
            weights p ^ 2 * centered p ^ 2 := by ring
        _ = _ := by rw [show centered p ^ 2 =
            ((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p from ordinaryCentered_sq p (hit p)]
    · rw [if_neg same]
  change ((1 - 1 / radius) + (∑ p ∈ primes, terms p)) ^ 2 = _
  rw [← expand]
  ring

/-- The exact local Selberg square with the coefficient sum normalized to one. -/
noncomputable def ordinaryMarkedSquare (primes : Finset ℕ) (radius : ℝ) (hit : ℕ → Prop) : ℝ :=
  ordinaryMarkedSquareNumerator primes radius hit /
    ((1 - 1 / radius) + ∑ p ∈ primes, ordinarySquarePrimeWeight radius p) ^ 2

theorem ordinarySquarePrimeWeight_nonneg {radius : ℝ} {p : ℕ}
    (primeAboveTwo : 2 < p) (inside : (p : ℝ) ≤ radius) : 0 ≤ ordinarySquarePrimeWeight radius p := by
  have primeReal : (2 : ℝ) < p := by exact_mod_cast primeAboveTwo
  have primeDenominator : 0 < (p : ℝ) - 2 := by linarith only [primeReal]
  have ordered : (p : ℝ) - 2 ≤ radius := by linarith only [inside]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one primeDenominator ordered)

theorem ordinaryMarkedSquare_normalizer_pos (primes : Finset ℕ) {radius : ℝ} (radiusLarge : 1 < radius)
    (within : ∀ p ∈ primes, 2 < p ∧ (p : ℝ) ≤ radius) :
    0 < ((1 - 1 / radius) + ∑ p ∈ primes, ordinarySquarePrimeWeight radius p) ^ 2 := by
  have constant : 0 < 1 - 1 / radius := sub_pos.mpr ((div_lt_one (zero_lt_one.trans radiusLarge)).mpr radiusLarge)
  have sumNonnegative : 0 ≤ ∑ p ∈ primes, ordinarySquarePrimeWeight radius p :=
    Finset.sum_nonneg (fun p member => ordinarySquarePrimeWeight_nonneg (within p member).1 (within p member).2)
  exact sq_pos_of_pos (add_pos_of_pos_of_nonneg constant sumNonnegative)

theorem ordinaryMarkedSquare_indicator_le (primes : Finset ℕ) {radius : ℝ} (radiusLarge : 1 < radius)
    (within : ∀ p ∈ primes, 2 < p ∧ (p : ℝ) ≤ radius) (hit : ℕ → Prop) :
    (if ∀ p ∈ primes, ¬ hit p then (1 : ℝ) else 0) ≤ ordinaryMarkedSquare primes radius hit := by
  classical
  have denominatorPositive := ordinaryMarkedSquare_normalizer_pos primes radiusLarge within
  by_cases avoided : ∀ p ∈ primes, ¬ hit p
  · have weighted : (∑ p ∈ primes, ordinarySquarePrimeWeight radius p * ordinaryCentered p (hit p)) =
        ∑ p ∈ primes, ordinarySquarePrimeWeight radius p := by
      apply Finset.sum_congr rfl
      intro p member
      simp [ordinaryCentered, avoided p member]
    rw [ite_eq_left avoided, ordinaryMarkedSquare, ordinaryMarkedSquareNumerator, weighted,
      div_self denominatorPositive.ne']
  · rw [ite_eq_right avoided, ordinaryMarkedSquare, ordinaryMarkedSquareNumerator]
    exact div_nonneg (sq_nonneg _) denominatorPositive.le

/-- The pilot's eligible high-marked prime generators, from the actual
radial cutoff and the actual ordinary sieve cutoff. -/
noncomputable def ordinaryActualHighSquarePrimes (length : ℝ) (mark : ℕ) : Finset ℕ :=
  ((Finset.range (⌊ordinaryMarkedSquareRadius length mark⌋₊ + 1)).filter fun p =>
    p.Prime ∧ 5 < p ∧ (p : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * length))

theorem ordinaryActualHighSquare_majorizes {length : ℝ} {mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ Real.exp ((65 / 192 : ℝ) * length))
    (hit : ℕ → Prop) :
    (if ∀ p : ℕ, p.Prime → 5 < p → (p : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * length) → ¬ hit p then
      (1 : ℝ) else 0) ≤ ordinaryMarkedSquare (ordinaryActualHighSquarePrimes length mark)
      (ordinaryMarkedSquareRadius length mark) hit := by
  classical
  have radiusLarge := ordinaryPilot_highSquareRadius_gt_one left right markPositive markUpper
  let primes := ordinaryActualHighSquarePrimes length mark
  have within (p : ℕ) (member : p ∈ primes) : 2 < p ∧ (p : ℝ) ≤ ordinaryMarkedSquareRadius length mark := by
    obtain ⟨inside, _, five, _⟩ := Finset.mem_filter.mp member
    exact ⟨(by decide : 2 < 5).trans five, (Nat.le_floor_iff (zero_lt_one.trans radiusLarge).le).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp inside))⟩
  have majorizes := ordinaryMarkedSquare_indicator_le primes radiusLarge within hit
  apply le_trans _ majorizes
  split
  · rename_i avoidAll
    have avoidPrime (p : ℕ) (member : p ∈ primes) : ¬hit p := by
      obtain ⟨_, prime, five, below⟩ := Finset.mem_filter.mp member
      exact avoidAll p prime five below
    rw [ite_eq_left avoidPrime]
  · split <;> norm_num

#print axioms ordinaryPilot_highSquareRadius
#print axioms ordinaryPilot_highSquareRadius_gt_one
#print axioms ordinarySquareSmallIndex
#print axioms ordinaryMarkedSquareNumerator_expansion
#print axioms ordinaryMarkedSquare_indicator_le
#print axioms ordinaryActualHighSquare_majorizes

end UnifiedSievePilot
