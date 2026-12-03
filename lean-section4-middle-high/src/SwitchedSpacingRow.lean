import SwitchedPrimeSpacing
import SwitchedSpacingBound
import SwitchedSpacingCaps
import SwitchedSpacingFreeze

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def switchedShortWindow (start upper length : ℝ) : Finset ℕ :=
  (Ioc ⌊exp (start * length)⌋₊ ⌊exp (upper * length)⌋₊).filter Nat.Prime

def switchedShortPairSum (inputs : Finset ℕ) (conductor : ℕ) : ℝ :=
  ∑ p ∈ inputs, ∑ q ∈ inputs,
    if p ≠ q ∧ (conductor : ℤ) ∣ (q : ℤ) - p then 1 / √(p : ℝ) * (1 / √(q : ℝ)) else 0

set_option maxHeartbeats 1000000 in
/-- Combining the exact discrete congruence sum with Abel summation gives the
spacing bound for any closed short window. -/
theorem switchedSpacing_window_bound {start upper length countUpper countLower : ℝ}
    (startPositive : 0 < start) (ordered : start ≤ upper) (lengthPositive : 0 < length)
    (twoBefore : 2 ≤ ⌊exp (start * length)⌋₊) (countUpperNonneg : 0 ≤ countUpper)
    (primeUpper : ∀ t ∈ Set.Icc (exp (start * length)) (exp (upper * length)),
      switchedSpacingPrimeCount t ≤ countUpper * t / log t)
    (primeLower : countLower * exp (start * length) / (start * length) ≤
      switchedSpacingPrimeCount (exp (start * length)))
    {conductor : ℕ} (conductorOdd : Odd conductor) :
    let last := exp (upper * length)
    let tail := exp (-(upper - start) * length / 2)
    (conductor : ℝ) * switchedShortPairSum (switchedShortWindow start upper length) conductor ≤
      last * (countUpper * (∫ v in 0..(upper - start), exp (-length * v / 2) / (upper - v)) -
        2 * countLower * tail * (1 - tail) / (start * length)) := by
  intro last tail
  let points := switchedShortWindow start upper length
  have support (p : ℕ) (member : p ∈ points) : 0 < p ∧ Odd p ∧ p ≤ ⌊last⌋₊ := by
    obtain ⟨inRange, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨above, below⟩ := Finset.mem_Ioc.mp inRange
    have notTwo : p ≠ 2 := (twoBefore.trans_lt above).ne'
    exact ⟨prime.pos, prime.odd_of_ne_two notTwo, below⟩
  have progression := switchedSpacing_shortPairSum_le (upper := ⌊last⌋₊) points conductorOdd support
  have abel := switchedSpacing_abel_bound startPositive ordered lengthPositive countUpperNonneg primeUpper primeLower
  have lastPos : 0 < last := exp_pos _
  have enlarge : (∑ p ∈ points, (√((⌊last⌋₊ : ℝ) / p) - 1)) ≤
      ∑ p ∈ points, (√last / √(p : ℝ) - 1) := by
    apply Finset.sum_le_sum
    intro p member
    rw [← Real.sqrt_div lastPos.le]
    exact sub_le_sub_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.floor_le lastPos.le) (by positivity))) _
  calc
    _ ≤ 2 * ∑ p ∈ points, (√((⌊last⌋₊ : ℝ) / p) - 1) := progression
    _ ≤ 2 * ∑ p ∈ points, (√last / √(p : ℝ) - 1) := mul_le_mul_of_nonneg_left enlarge (by norm_num)
    _ ≤ _ := by
      have scaled := mul_le_mul_of_nonneg_left abel lastPos.le
      convert scaled using 1
      dsimp [points, switchedShortWindow, last]
      field_simp [lastPos.ne']

set_option maxHeartbeats 1500000 in
theorem switchedSpacing_firstRow {length : ℝ} (left : 46.43 ≤ length)
    (cutoffLower : 2 ≤ ⌊exp ((3 / 32) * length)⌋₊)
    (primeUpper : ∀ t ∈ Set.Icc (exp ((3 / 32) * length)) (exp ((77 / 288) * length)),
      switchedSpacingPrimeCount t ≤ 1.25506 * t / log t)
    {conductor : ℕ} (conductorOdd : Odd conductor) :
    (conductor : ℝ) * switchedShortPairSum (switchedShortWindow (3 / 32) (77 / 288) length) conductor ≤
      exp ((77 / 288) * length) * (0.238 * 1.0499685558494) := by
  have lengthPositive : 0 < length := by linarith
  have bound := switchedSpacing_window_bound (start := 3 / 32) (upper := 77 / 288)
    (countUpper := 1.25506) (countLower := 0) (by norm_num) (by norm_num) lengthPositive cutoffLower
    (by norm_num) primeUpper (by simp; unfold switchedSpacingPrimeCount; positivity) conductorOdd
  have freeze := switchedSpacing_freeze_twoChords (length := length) (left := 46.43)
    (mid := 25 / 288) (last := 25 / 144) (upper := 77 / 288)
    left (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have difference : (77 / 288 : ℝ) - 3 / 32 = 25 / 144 := by norm_num
  simp only [difference, mul_zero, zero_mul, zero_div, sub_zero] at bound
  have frozen := mul_le_mul_of_nonneg_left freeze (by norm_num : (0 : ℝ) ≤ 1.25506)
  rw [show -(length / 2) = -length / 2 by ring] at frozen
  have exponents : (fun v : ℝ => exp (-length / 2 * v) / (77 / 288 - v)) =
      (fun v : ℝ => exp (-length * v / 2) / (77 / 288 - v)) := by
    funext v
    congr 2
    ring
  rw [exponents] at frozen
  exact bound.trans (mul_le_mul_of_nonneg_left (frozen.trans switchedSpacingFirstCap) (exp_pos _).le)

set_option maxHeartbeats 1500000 in
theorem switchedSpacing_secondRow {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67)
    (cutoffLower : 2 ≤ ⌊exp ((77 / 288) * length)⌋₊)
    (primeUpper : ∀ t ∈ Set.Icc (exp ((77 / 288) * length)) (exp ((17 / 48) * length)),
      switchedSpacingPrimeCount t ≤ 1.25506 * t / log t)
    (primeLower : 0.9 * exp ((77 / 288) * length) / ((77 / 288) * length) ≤
      switchedSpacingPrimeCount (exp ((77 / 288) * length)))
    {conductor : ℕ} (conductorOdd : Odd conductor) :
    (conductor : ℝ) * switchedShortPairSum (switchedShortWindow (77 / 288) (17 / 48) length) conductor ≤
      exp ((17 / 48) * length) * (0.456 * 0.2831673914306) := by
  have lengthPositive : 0 < length := by linarith
  have bound := switchedSpacing_window_bound (start := 77 / 288) (upper := 17 / 48)
    (countUpper := 1.25506) (countLower := 0.9) (by norm_num) (by norm_num) lengthPositive cutoffLower
    (by norm_num) primeUpper primeLower conductorOdd
  have freeze := switchedSpacing_freeze_twoChords (length := length) (left := 46.43)
    (mid := 25 / 576) (last := 25 / 288) (upper := 17 / 48)
    left (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have difference : (17 / 48 : ℝ) - 77 / 288 = 25 / 288 := by norm_num
  simp only [difference] at bound
  have frozen := mul_le_mul_of_nonneg_left freeze (by norm_num : (0 : ℝ) ≤ 1.25506)
  have exponents : (fun v : ℝ => exp (-(length / 2) * v) / (17 / 48 - v)) =
      (fun v : ℝ => exp (-length * v / 2) / (17 / 48 - v)) := by
    funext v
    congr 2
    ring
  rw [exponents] at frozen
  have aboveOne : 1 ≤ (25 / 288 : ℝ) * length / 2 := by linarith
  have aboveTwo : 2 ≤ exp ((25 / 288 : ℝ) * length / 2) := by
    linarith [Real.add_one_le_exp ((25 / 288 : ℝ) * length / 2)]
  have belowHalf : exp (-(25 / 288 : ℝ) * length / 2) ≤ 1 / 2 := by
    rw [show -(25 / 288 : ℝ) * length / 2 = -((25 / 288) * length / 2) by ring,
      Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have subtract := switchedSpacing_freeze_subtraction (width := 25 / 288) lengthPositive right (by norm_num) belowHalf
  have charged := mul_le_mul_of_nonneg_left subtract (by norm_num : (0 : ℝ) ≤ 2 * 0.9 / (77 / 288))
  have normalized : 2 * (0.9 : ℝ) * exp (-(46.67 : ℝ) * (25 / 288) / 2) *
      (1 - exp (-(46.67 : ℝ) * (25 / 288) / 2)) / ((77 / 288) * 46.67) ≤
      2 * 0.9 * exp (-(25 / 288 : ℝ) * length / 2) *
      (1 - exp (-(25 / 288 : ℝ) * length / 2)) / ((77 / 288) * length) := by
    rw [show -(46.67 : ℝ) * (25 / 288) / 2 = -(25 / 288 : ℝ) * 46.67 / 2 by ring]
    convert charged using 1 <;> ring
  exact bound.trans (mul_le_mul_of_nonneg_left ((sub_le_sub frozen normalized).trans switchedSpacingSecondCap)
    (exp_pos _).le)

#print axioms switchedSpacing_window_bound
#print axioms switchedSpacing_firstRow
#print axioms switchedSpacing_secondRow

end
end UnifiedSievePilot
