import RSBounds.PsiFinite.BaseCert
import ChenSections.SectionFour.Directed
import Mathlib

/-! Reuse the audited reciprocal bitmap and directed rounding from the
historical Section 4 certificate. The finite comparison is isolated from
the Selberg and analytic modules. -/

namespace ChenSections.SectionFour.ShortReciprocalCertificate

open Finset

def scaledWeight (prime : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add 1000000000000000 prime) 1) prime

def intervalSum (start stop : ℕ) : ℕ :=
  ∑ prime ∈ (Ioc start stop).filter Nat.Prime, scaledWeight prime

/-- Sum reciprocal weights on a bitmap by halving the range of odd candidates. -/
noncomputable def bitmapSum (depth : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun first bits => Bool.rec 0 (scaledWeight first) (bits.testBit 0))
    (fun depth sumHalf first bits =>
      let width := Nat.shiftLeft 1 depth
      Bool.rec
        (Nat.add
          (sumHalf first (Nat.land bits (Nat.sub (Nat.shiftLeft 1 width) 1)))
          (sumHalf (Nat.add first (Nat.mul 2 width)) (Nat.shiftRight bits width)))
        0 (Nat.beq bits 0)) depth

private theorem bitmapSum_succ (depth first bits : ℕ) :
    bitmapSum (depth + 1) first bits = if bits = 0 then 0 else
      bitmapSum depth first (bits &&& (2 ^ (2 ^ depth) - 1)) +
        bitmapSum depth (first + 2 * 2 ^ depth) (bits >>> 2 ^ depth) := by
  change Bool.rec (motive := fun _ => ℕ)
    (bitmapSum depth first (bits &&& ((1 <<< (1 <<< depth)) - 1)) +
      bitmapSum depth (first + 2 * (1 <<< depth)) (bits >>> (1 <<< depth)))
    0 (Nat.beq bits 0) = _
  simp only [Nat.one_shiftLeft]
  by_cases zero : bits = 0
  · simp [zero]
  · have nonzero : Nat.beq bits 0 = false := by
      rw [Bool.eq_false_iff]
      exact fun present => zero (Nat.eq_of_beq_eq_true present)
    simp [nonzero, zero]

theorem bitmapSum_eq (depth first bits : ℕ) :
    bitmapSum depth first bits = ∑ i ∈ range (2 ^ depth),
      if bits.testBit i then scaledWeight (first + 2 * i) else 0 := by
  induction depth generalizing first bits with
  | zero =>
    simp only [pow_zero, sum_range_one, mul_zero, add_zero]
    change Bool.rec (motive := fun _ => ℕ) 0 (scaledWeight first) (bits.testBit 0) = _
    cases bits.testBit 0 <;> rfl
  | succ depth previous =>
    rw [bitmapSum_succ, pow_succ, mul_two, sum_range_add]
    by_cases zero : bits = 0
    · simp [zero]
    · rw [ite_eq_right zero, previous, previous]
      apply congrArg₂ Nat.add
      · refine sum_congr rfl fun i member => ?_
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        simp [mem_range.mp member]
      · refine sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_shiftRight,
          show first + 2 * 2 ^ depth + 2 * i = first + 2 * (2 ^ depth + i) by ring]

noncomputable def segmentBitmap (first depth : ℕ) : ℕ :=
  let width := Nat.shiftLeft 1 depth
  let stop := Nat.add (Nat.sub first 1) (Nat.mul 2 width)
  PsiFinite.primeBitsOf first width stop stop PsiFinite.basePrimes []

theorem segmentBitmap_testBit {first depth : ℕ} (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first)
    (covered : first - 1 + 2 * 2 ^ depth ≤ PsiFinite.baseCover) (i : ℕ) :
    (segmentBitmap first depth).testBit i = true ↔ i < 2 ^ depth ∧ (first + 2 * i).Prime := by
  unfold segmentBitmap
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [show Nat.shiftLeft 1 depth = 2 ^ depth from Nat.one_shiftLeft depth]
  apply PsiFinite.primeBitsOf_testBit PsiFinite.baseFacts.sorted ?_ ?_ firstOdd firstLower ?_ i
  · intro divisor member
    obtain ⟨prime, odd⟩ := PsiFinite.baseFacts.prime divisor member
    have lower := prime.two_le
    exact ⟨odd, by omega⟩
  · intro prime primality odd square
    exact PsiFinite.baseFacts.complete prime primality odd (square.trans covered)
  · intro j member
    omega

private theorem intervalSum_eq_oddRange {first width : ℕ}
    (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first) :
    intervalSum (first - 1) (first - 1 + 2 * width) = ∑ i ∈ range width,
      if (first + 2 * i).Prime then scaledWeight (first + 2 * i) else 0 := by
  unfold intervalSum
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => first + 2 * i) ?_ ?_ ?_ ?_
  · intro i member
    obtain ⟨index, prime⟩ := mem_filter.mp member
    have upper := mem_range.mp index
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, prime⟩
  · intro i _ j _ equal
    omega
  · intro prime member
    obtain ⟨interval, primality⟩ := mem_filter.mp member
    obtain ⟨lower, upper⟩ := mem_Ioc.mp interval
    rcases primality.eq_two_or_odd with two | odd
    · omega
    · have same : first + 2 * ((prime - first) / 2) = prime := by omega
      refine ⟨(prime - first) / 2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, same⟩
      simpa only [same] using primality
  · intro i member
    rfl

theorem intervalSum_eq_of_bitmap {first depth bits total : ℕ}
    (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first)
    (covered : first - 1 + 2 * 2 ^ depth ≤ PsiFinite.baseCover)
    (bitmap : segmentBitmap first depth = bits) (sum : bitmapSum depth first bits = total) :
    intervalSum (first - 1) (first - 1 + 2 * 2 ^ depth) = total := by
  rw [intervalSum_eq_oddRange firstOdd firstLower]
  calc
    _ = ∑ i ∈ range (2 ^ depth),
        if (segmentBitmap first depth).testBit i then scaledWeight (first + 2 * i) else 0 := by
      refine sum_congr rfl fun i member => ?_
      have spec := segmentBitmap_testBit firstOdd firstLower covered i
      by_cases prime : (first + 2 * i).Prime
      · have bit := spec.mpr ⟨mem_range.mp member, prime⟩
        simp [prime, bit]
      · have bit : (segmentBitmap first depth).testBit i = false := by
          rw [Bool.eq_false_iff]
          exact fun present => prime (spec.mp present).2
        simp [prime, bit]
    _ = bitmapSum depth first (segmentBitmap first depth) := (bitmapSum_eq _ _ _).symm
    _ = total := by rw [bitmap, sum]

theorem intervalSum_add {start middle stop : ℕ} (left : start ≤ middle) (right : middle ≤ stop) :
    intervalSum start stop = intervalSum start middle + intervalSum middle stop := by
  have union : (Ioc start middle).filter Nat.Prime ∪ (Ioc middle stop).filter Nat.Prime =
      (Ioc start stop).filter Nat.Prime := by
    ext prime
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro (⟨⟨lower, upper⟩, primality⟩ | ⟨⟨lower, upper⟩, primality⟩)
      · exact ⟨⟨lower, upper.trans right⟩, primality⟩
      · exact ⟨⟨left.trans_lt lower, upper⟩, primality⟩
    · rintro ⟨⟨lower, upper⟩, primality⟩
      rcases le_or_gt prime middle with before | after
      · exact Or.inl ⟨⟨lower, before⟩, primality⟩
      · exact Or.inr ⟨⟨after, upper⟩, primality⟩
  have apart : Disjoint ((Ioc start middle).filter Nat.Prime) ((Ioc middle stop).filter Nat.Prime) := by
    refine disjoint_left.mpr fun prime first second => ?_
    have upper := (mem_Ioc.mp (mem_filter.mp first).1).2
    have lower := (mem_Ioc.mp (mem_filter.mp second).1).1
    omega
  unfold intervalSum
  rw [← union, sum_union apart]

theorem prefixSum_eq {stop : ℕ} (stopLower : 2 ≤ stop) :
    (∑ p ∈ (Icc 0 stop).filter Nat.Prime, (10 ^ 15 + p - 1) / p) =
      500000000000000 + intervalSum 2 stop := by
  have split : (Icc 0 stop).filter Nat.Prime = insert 2 ((Ioc 2 stop).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_insert, Nat.zero_le, true_and, mem_Ioc]
    constructor
    · rintro ⟨upper, prime⟩
      have lower := prime.two_le
      by_cases two : p = 2
      · exact Or.inl two
      · exact Or.inr ⟨⟨by omega, upper⟩, prime⟩
    · rintro (rfl | ⟨⟨_, upper⟩, prime⟩)
      · exact ⟨stopLower, Nat.prime_two⟩
      · exact ⟨upper, prime⟩
  have absent : 2 ∉ (Ioc 2 stop).filter Nat.Prime := by simp
  change (∑ p ∈ (Icc 0 stop).filter Nat.Prime, scaledWeight p) = _
  rw [split, sum_insert absent, intervalSum]
  rw [show scaledWeight 2 = 500000000000000 from rfl]

end ChenSections.SectionFour.ShortReciprocalCertificate

namespace ChenSections.SectionFour

open scoped BigOperators

noncomputable section

/-- The reciprocal sum over true primes at most the real endpoint. -/
def shortReciprocalPrefix (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)

namespace ShortReciprocalBlocks

open Finset

theorem shortReciprocalPrefix_le_of_floor_le {left right : ℝ} (ordered : ⌊left⌋₊ ≤ ⌊right⌋₊) :
    shortReciprocalPrefix left ≤ shortReciprocalPrefix right := by
  unfold shortReciprocalPrefix
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p member
    obtain ⟨interval, prime⟩ := mem_filter.mp member
    obtain ⟨lower, upper⟩ := mem_Icc.mp interval
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lower, upper.trans ordered⟩, prime⟩
  · intro p _ _
    positivity

theorem shortReciprocalPrefix_mono : Monotone shortReciprocalPrefix := by
  intro left right ordered
  exact shortReciprocalPrefix_le_of_floor_le (Nat.floor_mono ordered)

end ShortReciprocalBlocks

end

end ChenSections.SectionFour

open Finset Real

namespace ChenSections.SectionFour

noncomputable section

open ShortReciprocalCertificate (scaledWeight)

private theorem scaledWeight_bounds {p : ℕ} (prime : p.Prime) :
    ((scaledWeight p : ℝ) - 1) / 1000000000000000 ≤ 1 / (p : ℝ) ∧
      1 / (p : ℝ) ≤ (scaledWeight p : ℝ) / 1000000000000000 := by
  have remainder := Nat.mod_lt (1000000000000000 + p - 1) prime.pos
  have division := Nat.mod_add_div (1000000000000000 + p - 1) p
  change (1000000000000000 + p - 1) % p + p * scaledWeight p = 1000000000000000 + p - 1 at division
  have pPositive : (0 : ℝ) < p := by exact_mod_cast prime.pos
  have upper : p * scaledWeight p ≤ 1000000000000000 + p := by omega
  have lower : 1000000000000000 ≤ p * scaledWeight p := by omega
  have upperReal : (p : ℝ) * (scaledWeight p : ℝ) ≤ 1000000000000000 + p := by exact_mod_cast upper
  have lowerReal : (1000000000000000 : ℝ) ≤ (p : ℝ) * (scaledWeight p : ℝ) := by exact_mod_cast lower
  constructor
  · apply (div_le_div_iff₀ (by norm_num) pPositive).2
    nlinarith only [upperReal]
  · apply (div_le_div_iff₀ pPositive (by norm_num)).2
    simpa only [one_mul, mul_one, mul_comm] using lowerReal

/-- An integer ceiling sum gives both bounds, with at most one unit lost per prime. -/
theorem shortReciprocalPrefix_bounds_of_scaled_sum {stop count total : ℕ}
    (countExact : ((Icc 0 stop).filter Nat.Prime).card = count)
    (rounded : (∑ p ∈ (Icc 0 stop).filter Nat.Prime, scaledWeight p) = total) :
    ((total : ℝ) - count) / 1000000000000000 ≤ shortReciprocalPrefix (stop : ℝ) ∧
      shortReciprocalPrefix (stop : ℝ) ≤ (total : ℝ) / 1000000000000000 := by
  unfold shortReciprocalPrefix
  rw [Nat.floor_natCast]
  have totalCast : (∑ p ∈ (Icc 0 stop).filter Nat.Prime, (scaledWeight p : ℝ)) = (total : ℝ) := by
    rw [← Nat.cast_sum, rounded]
  constructor
  · calc
      _ = ∑ p ∈ (Icc 0 stop).filter Nat.Prime, ((scaledWeight p : ℝ) - 1) / 1000000000000000 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, totalCast]
        simp [countExact]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (scaledWeight_bounds (mem_filter.mp hp).2).1
  · calc
      _ ≤ ∑ p ∈ (Icc 0 stop).filter Nat.Prime, (scaledWeight p : ℝ) / 1000000000000000 :=
        Finset.sum_le_sum fun p hp => (scaledWeight_bounds (mem_filter.mp hp).2).2
      _ = _ := by rw [← Finset.sum_div, totalCast]

/-- The strict prefix used by the left limit of the reciprocal-prime distribution. -/
def shortReciprocalPrefixBefore (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iio ⌈x⌉₊).filter Nat.Prime, 1 / (p : ℝ)

end
end ChenSections.SectionFour
