import Mathlib

namespace UnifiedSievePilot

open scoped BigOperators

private theorem reciprocalDifference_sum (start count : ℕ) :
    (∑ i ∈ Finset.range count, ((1 : ℝ) / ((start + i : ℕ) : ℝ) -
      1 / ((start + i + 1 : ℕ) : ℝ))) =
      1 / (start : ℝ) - 1 / ((start + count : ℕ) : ℝ) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ, ih]
    change _ = (1 : ℝ) / start - 1 / ((start + count + 1 : ℕ) : ℝ)
    ring

private theorem reciprocalCorrection_sum {lower upper : ℕ} (ordered : lower ≤ upper) :
    (∑ n ∈ Finset.Ioc lower upper, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
      1 / (lower : ℝ) - 1 / (upper : ℝ) := by
  let shift : ℕ ↪ ℕ := ⟨fun i => lower + i + 1, by intro a b equal; simp only at equal; omega⟩
  have reindex : Finset.Ioc lower upper = (Finset.range (upper - lower)).map shift := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range]
    constructor
    · intro bounds
      refine ⟨n - (lower + 1), by omega, ?_⟩
      change lower + (n - (lower + 1)) + 1 = n
      omega
    · rintro ⟨i, inRange, image⟩
      change lower + i + 1 = n at image
      constructor <;> omega
  rw [reindex, Finset.sum_map]
  have endpoints : lower + (upper - lower) = upper := by omega
  calc
    _ = ∑ i ∈ Finset.range (upper - lower), ((1 : ℝ) / ((lower + i : ℕ) : ℝ) -
          1 / ((lower + i + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      change (1 : ℝ) / (((lower + i + 1 : ℕ) : ℝ) - 1) - 1 / ((lower + i + 1 : ℕ) : ℝ) = _
      have denominator : (((lower + i + 1 : ℕ) : ℝ) - 1) = ((lower + i : ℕ) : ℝ) := by
        push_cast
        ring
      rw [denominator]
    _ = _ := by rw [reciprocalDifference_sum, endpoints]

/-- Convert the actual gross weights (1/(q-1)) to the harmonic
weights (1/q). The finite correction is paid once by telescoping over
all integers, for any ramp bounded above by one. -/
theorem highSquareGross_oneOverSub_le_oneOver {lower upper : ℕ} {weight : ℕ → ℝ}
    (positive : 0 < lower) (ordered : lower ≤ upper)
    (weightCap : ∀ q ∈ (Finset.Ioc lower upper).filter Nat.Prime, weight q ≤ 1) :
    (∑ q ∈ (Finset.Ioc lower upper).filter Nat.Prime, weight q / ((q : ℝ) - 1)) ≤
      (∑ q ∈ (Finset.Ioc lower upper).filter Nat.Prime, weight q / (q : ℝ)) + 1 / (lower : ℝ) := by
  have correctionNonneg (q : ℕ) (inside : q ∈ Finset.Ioc lower upper) :
      0 ≤ (1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ) := by
    have two : (1 : ℝ) < q := by
      exact_mod_cast (show 1 < q by have below := (Finset.mem_Ioc.mp inside).1; omega)
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr two) (by linarith)
  have contribution :
      (∑ q ∈ (Finset.Ioc lower upper).filter Nat.Prime,
        (weight q / ((q : ℝ) - 1) - weight q / (q : ℝ))) ≤
          ∑ q ∈ (Finset.Ioc lower upper).filter Nat.Prime,
            ((1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
    apply Finset.sum_le_sum
    intro q member
    calc
      _ = weight q * (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (correctionNonneg q (Finset.mem_filter.mp member).1)
        (weightCap q member)
  have enlarge :
      (∑ q ∈ (Finset.Ioc lower upper).filter Nat.Prime,
        ((1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ))) ≤
      ∑ q ∈ Finset.Ioc lower upper, ((1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q member _ => correctionNonneg q member)
  have difference := (contribution.trans enlarge).trans_eq (reciprocalCorrection_sum ordered)
  rw [Finset.sum_sub_distrib] at difference
  linarith only [difference, show (0 : ℝ) ≤ 1 / (upper : ℝ) by positivity]

/-- Pair each odd prime with the next even integer. The even correction is
at least half the prime correction, so a third of the full telescoping
payment can be saved. -/
theorem ordinaryGross_oneOverSub_le_oneOver_twoThirds {lower upper : ℕ}
    (lowerEnough : 2 ≤ lower) (ordered : lower ≤ upper) :
    (∑ prime ∈ (Finset.Ioc lower upper).filter Nat.Prime, (1 : ℝ) / ((prime : ℝ) - 1)) ≤
      (∑ prime ∈ (Finset.Ioc lower upper).filter Nat.Prime, (1 : ℝ) / (prime : ℝ)) +
        (2 / 3) * (1 / (lower : ℝ)) := by
  let primes := (Finset.Ioc lower upper).filter Nat.Prime
  let successor : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let correction (n : ℕ) : ℝ := 1 / ((n : ℝ) - 1) - 1 / (n : ℝ)
  have odd {n : ℕ} (membership : n ∈ primes) : n % 2 = 1 := by
    obtain ⟨range, property⟩ := Finset.mem_filter.mp membership
    have below := (Finset.mem_Ioc.mp range).1
    rcases property.eq_two_or_odd with isTwo | isOdd
    · omega
    · exact isOdd
  have separated : Disjoint primes (primes.map successor) := by
    apply Finset.disjoint_left.mpr
    intro n prime paired
    obtain ⟨p, hp, isSuccessor⟩ := Finset.mem_map.mp paired
    change p + 1 = n at isSuccessor
    have first := odd prime
    have second := odd hp
    omega
  have contained : primes ∪ primes.map successor ⊆ Finset.Ioc lower (upper + 1) := by
    intro n member
    rcases Finset.mem_union.mp member with hp | paired
    · have range := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨range.1, range.2.trans (Nat.le_succ upper)⟩
    · obtain ⟨p, hp, isSuccessor⟩ := Finset.mem_map.mp paired
      have range := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      change p + 1 = n at isSuccessor
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have correctionsNonneg {n : ℕ} (membership : n ∈ Finset.Ioc lower (upper + 1)) :
      0 ≤ correction n := by
    have fromLower := (Finset.mem_Ioc.mp membership).1
    have large : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    unfold correction
    exact sub_nonneg.mpr
      (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr large) (by linarith only))
  have nextHalf (p : ℕ) (membership : p ∈ primes) : (1 / 2 : ℝ) * correction p ≤ correction (successor p) := by
    have fromLower := (Finset.mem_Ioc.mp (Finset.mem_filter.mp membership).1).1
    have large : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have positive : 0 < (p : ℝ) := by linarith only [large]
    have beforePositive : 0 < (p : ℝ) - 1 := by linarith only [large]
    have afterPositive : 0 < (p : ℝ) + 1 := by positivity
    change (1 / 2 : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
      1 / (((p + 1 : ℕ) : ℝ) - 1) - 1 / ((p + 1 : ℕ) : ℝ)
    push_cast
    rw [add_sub_cancel_right]
    have first : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) =
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [positive.ne', beforePositive.ne']
      <;> ring
    have second : 1 / (p : ℝ) - 1 / ((p : ℝ) + 1) =
        1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
      field_simp [positive.ne', afterPositive.ne']
      <;> ring
    rw [first, second, mul_one_div, div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_nonneg positive.le (sub_nonneg.mpr large)]
  have paired : (1 / 2 : ℝ) * (∑ prime ∈ primes, correction prime) ≤
      ∑ n ∈ primes.map successor, correction n := by
    rw [Finset.mul_sum, Finset.sum_map]
    exact Finset.sum_le_sum nextHalf
  have enlarged : (∑ n ∈ primes ∪ primes.map successor, correction n) ≤
      ∑ n ∈ Finset.Ioc lower (upper + 1), correction n :=
    Finset.sum_le_sum_of_subset_of_nonneg contained (fun n member _ => correctionsNonneg member)
  rw [Finset.sum_union separated, reciprocalCorrection_sum (ordered.trans (Nat.le_succ upper))] at enlarged
  have nonnegative : 0 ≤ (1 : ℝ) / ((upper + 1 : ℕ) : ℝ) := by positivity
  have combined : (∑ prime ∈ primes, correction prime) ≤ (2 / 3) * (1 / (lower : ℝ)) := by
    linarith only [paired, enlarged, nonnegative]
  simp only [correction, primes, Finset.sum_sub_distrib] at combined
  linarith only [combined]

#print axioms highSquareGross_oneOverSub_le_oneOver
#print axioms ordinaryGross_oneOverSub_le_oneOver_twoThirds

end UnifiedSievePilot
