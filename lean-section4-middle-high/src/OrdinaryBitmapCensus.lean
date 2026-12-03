import RSBounds.PsiFinite.Bits
import OrdinaryBitmapBase
import PilotMarkedBandReciprocal

namespace UnifiedSievePilot

open Finset

/-- Weighted sums on odd candidates encoded as bits, by recursively summing
the two halves. The zero check skips unoccupied intervals. -/
noncomputable def ordinaryBitmapSum (weight : ℕ → ℕ) (depth : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun first bits => Bool.rec 0 (weight first) (bits.testBit 0))
    (fun depth sumHalf first bits =>
      let width := Nat.shiftLeft 1 depth
      Bool.rec
        (Nat.add
          (sumHalf first (Nat.land bits (Nat.sub (Nat.shiftLeft 1 width) 1)))
          (sumHalf (Nat.add first (Nat.mul 2 width)) (Nat.shiftRight bits width)))
        0 (Nat.beq bits 0)) depth

private theorem ordinaryBitmapSum_succ (weight : ℕ → ℕ) (depth first bits : ℕ) :
    ordinaryBitmapSum weight (depth + 1) first bits = if bits = 0 then 0 else
      ordinaryBitmapSum weight depth first (bits &&& (2 ^ (2 ^ depth) - 1)) +
        ordinaryBitmapSum weight depth (first + 2 * 2 ^ depth) (bits >>> 2 ^ depth) := by
  change Bool.rec (motive := fun _ => ℕ)
    (ordinaryBitmapSum weight depth first (bits &&& ((1 <<< (1 <<< depth)) - 1)) +
      ordinaryBitmapSum weight depth (first + 2 * (1 <<< depth)) (bits >>> (1 <<< depth)))
    0 (Nat.beq bits 0) = _
  simp only [Nat.one_shiftLeft]
  by_cases zero : bits = 0
  · simp [zero]
  · have nonzero : Nat.beq bits 0 = false := by
      rw [Bool.eq_false_iff]
      exact fun present => zero (Nat.eq_of_beq_eq_true present)
    simp [nonzero, zero]

theorem ordinaryBitmapSum_eq (weight : ℕ → ℕ) (depth first bits : ℕ) :
    ordinaryBitmapSum weight depth first bits = ∑ i ∈ range (2 ^ depth),
      if bits.testBit i then weight (first + 2 * i) else 0 := by
  induction depth generalizing first bits with
  | zero =>
    simp only [pow_zero, sum_range_one, mul_zero, add_zero]
    change Bool.rec (motive := fun _ => ℕ) 0 (weight first) (bits.testBit 0) = _
    cases bits.testBit 0 <;> rfl
  | succ depth previous =>
    rw [ordinaryBitmapSum_succ, pow_succ, mul_two, sum_range_add]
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

/-- One block of prime bits. The same verified block may be reused for
several price bands that cut across it. -/
noncomputable def ordinaryPrimeBitmap (first depth : ℕ) : ℕ :=
  let width := Nat.shiftLeft 1 depth
  let stop := Nat.add (Nat.sub first 1) (Nat.mul 2 width)
  PsiFinite.primeBitsOf first width stop stop ordinaryBitmapBasePrimes []

theorem ordinaryPrimeBitmap_testBit {first depth : ℕ} (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first)
    (covered : first - 1 + 2 * 2 ^ depth ≤ ordinaryBitmapBaseLimit) (i : ℕ) :
    (ordinaryPrimeBitmap first depth).testBit i = true ↔ i < 2 ^ depth ∧ (first + 2 * i).Prime := by
  unfold ordinaryPrimeBitmap
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [show Nat.shiftLeft 1 depth = 2 ^ depth from Nat.one_shiftLeft depth]
  apply PsiFinite.primeBitsOf_testBit ordinaryBitmapBasePrimes_sorted ordinaryBitmapBasePrimes_odd ?_ firstOdd firstLower ?_ i
  · intro prime primality odd square
    exact ordinaryBitmapBasePrimes_complete primality odd square covered
  · intro j member
    omega

def ordinaryPrimeIntervalTicks (weight : ℕ → ℕ) (start stop : ℕ) : ℕ :=
  ∑ prime ∈ (Ioc start stop).filter Nat.Prime, weight prime

theorem ordinaryPrimeIntervalTicks_add (weight : ℕ → ℕ) {start middle stop : ℕ}
    (left : start ≤ middle) (right : middle ≤ stop) :
    ordinaryPrimeIntervalTicks weight start stop =
      ordinaryPrimeIntervalTicks weight start middle + ordinaryPrimeIntervalTicks weight middle stop := by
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
  unfold ordinaryPrimeIntervalTicks
  rw [← union, sum_union apart]

theorem ordinaryPrimeIntervalTicks_join (weight : ℕ → ℕ)
    {start middle stop leftTotal rightTotal total : ℕ} (left : start ≤ middle) (right : middle ≤ stop)
    (first : ordinaryPrimeIntervalTicks weight start middle = leftTotal)
    (last : ordinaryPrimeIntervalTicks weight middle stop = rightTotal) (totals : leftTotal + rightTotal = total) :
    ordinaryPrimeIntervalTicks weight start stop = total := by
  rw [ordinaryPrimeIntervalTicks_add weight left right, first, last, totals]

private theorem ordinaryPrimeIntervalTicks_eq_oddRange (weight : ℕ → ℕ) {first width : ℕ}
    (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first) :
    ordinaryPrimeIntervalTicks weight (first - 1) (first - 1 + 2 * width) = ∑ i ∈ range width,
      if (first + 2 * i).Prime then weight (first + 2 * i) else 0 := by
  unfold ordinaryPrimeIntervalTicks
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

/-- Keep just the candidate positions belonging to one marked band. -/
noncomputable def ordinaryBitmapWindowSum (weight : ℕ → ℕ) (depth first bits offset width : ℕ) : ℕ :=
  ordinaryBitmapSum weight depth (first + 2 * offset) ((bits >>> offset) &&& (2 ^ width - 1))

theorem ordinaryPrimeIntervalTicks_eq_of_bitmapWindow (weight : ℕ → ℕ)
    {first depth bits offset width total : ℕ} (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first)
    (covered : first - 1 + 2 * 2 ^ depth ≤ ordinaryBitmapBaseLimit)
    (inside : offset + width ≤ 2 ^ depth) (bitmap : ordinaryPrimeBitmap first depth = bits)
    (subtotal : ordinaryBitmapWindowSum weight depth first bits offset width = total) :
    ordinaryPrimeIntervalTicks weight ((first + 2 * offset) - 1) ((first + 2 * offset) - 1 + 2 * width) = total := by
  rw [← subtotal, ← bitmap, ordinaryBitmapWindowSum, ordinaryBitmapSum_eq,
    ordinaryPrimeIntervalTicks_eq_oddRange weight (by omega) (by omega)]
  have widthBound : width ≤ 2 ^ depth := by omega
  rw [← sum_subset (range_mono widthBound)]
  · apply sum_congr rfl
    intro i member
    have inWindow : i < width := mem_range.mp member
    have index : offset + i < 2 ^ depth := by omega
    have number : first + 2 * offset + 2 * i = first + 2 * (offset + i) := by omega
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    simp only [inWindow, decide_true, Bool.and_true]
    by_cases prime : (first + 2 * (offset + i)).Prime
    · have bit := (ordinaryPrimeBitmap_testBit firstOdd firstLower covered (offset + i)).mpr ⟨index, prime⟩
      simp [number, prime, bit, Nat.add_comm i offset]
    · have bit : (ordinaryPrimeBitmap first depth).testBit (offset + i) = false := by
        rw [Bool.eq_false_iff]
        exact fun present => prime ((ordinaryPrimeBitmap_testBit firstOdd firstLower covered (offset + i)).mp present).2
      simp [number, prime, bit, Nat.add_comm i offset]
  · intro i _ inLower
    have notBelow : ¬ i < width := fun below => inLower (mem_range.mpr below)
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [notBelow]

abbrev ordinaryReciprocalTicks := markedReciprocalTicks

theorem ordinaryPrimeInterval_count (start stop : ℕ) :
    ordinaryPrimeIntervalTicks (fun _ => 1) start stop = ((Ioc start stop).filter Nat.Prime).card := by
  simp [ordinaryPrimeIntervalTicks]

theorem ordinaryPrimeInterval_noPrimes {start stop : ℕ}
    (zero : ordinaryPrimeIntervalTicks (fun _ => 1) start stop = 0) :
    ∀ p, start < p → p ≤ stop → ¬ p.Prime := by
  rw [ordinaryPrimeInterval_count, Finset.card_eq_zero] at zero
  intro p lower upper prime
  have member : p ∈ (Ioc start stop).filter Nat.Prime := Finset.mem_filter.mpr ⟨mem_Ioc.mpr ⟨lower, upper⟩, prime⟩
  simp [zero] at member

theorem ordinaryPrimeInterval_harmonic {start stop ticks : ℕ}
    (computed : ordinaryPrimeIntervalTicks ordinaryReciprocalTicks start stop = ticks) :
    (∑ p ∈ (Ioc start stop).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      (ticks : ℝ) / markedReciprocalScale := by
  calc
    _ ≤ ∑ p ∈ (Ioc start stop).filter Nat.Prime, (ordinaryReciprocalTicks p : ℝ) / markedReciprocalScale :=
      sum_le_sum fun p member => markedReciprocalTicks_upper (Finset.mem_filter.mp member).2.one_lt
    _ = _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      change (ordinaryPrimeIntervalTicks ordinaryReciprocalTicks start stop : ℝ) / markedReciprocalScale = _
      rw [computed]

#print axioms ordinaryPrimeIntervalTicks_eq_of_bitmapWindow
#print axioms ordinaryPrimeInterval_harmonic

end UnifiedSievePilot
