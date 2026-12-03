import OrdinaryBitmapCensus
import SwitchedBitmapBase

namespace UnifiedSievePilot

open Finset

noncomputable def switchedPrimeBitmap (first depth : ℕ) : ℕ :=
  let width := Nat.shiftLeft 1 depth
  let stop := Nat.add (Nat.sub first 1) (Nat.mul 2 width)
  PsiFinite.primeBitsOf first width stop stop switchedBitmapBasePrimes []

theorem switchedPrimeBitmap_testBit {first depth : ℕ} (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first)
    (covered : first - 1 + 2 * 2 ^ depth ≤ switchedBitmapBaseLimit) (i : ℕ) :
    (switchedPrimeBitmap first depth).testBit i = true ↔ i < 2 ^ depth ∧ (first + 2 * i).Prime := by
  unfold switchedPrimeBitmap
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [show Nat.shiftLeft 1 depth = 2 ^ depth from Nat.one_shiftLeft depth]
  apply PsiFinite.primeBitsOf_testBit switchedBitmapBasePrimes_sorted switchedBitmapBasePrimes_odd ?_ firstOdd firstLower ?_ i
  · intro prime primality odd square
    exact switchedBitmapBasePrimes_complete primality odd square covered
  · intro j member
    omega

private theorem switchedPrimeIntervalTicks_eq_oddRange (weight : ℕ → ℕ) {first width : ℕ}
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

theorem switchedPrimeIntervalTicks_eq_of_bitmapWindow (weight : ℕ → ℕ)
    {first depth bits offset width total : ℕ} (firstOdd : first % 2 = 1) (firstLower : 3 ≤ first)
    (covered : first - 1 + 2 * 2 ^ depth ≤ switchedBitmapBaseLimit)
    (inside : offset + width ≤ 2 ^ depth) (bitmap : switchedPrimeBitmap first depth = bits)
    (subtotal : ordinaryBitmapWindowSum weight depth first bits offset width = total) :
    ordinaryPrimeIntervalTicks weight ((first + 2 * offset) - 1) ((first + 2 * offset) - 1 + 2 * width) = total := by
  rw [← subtotal, ← bitmap, ordinaryBitmapWindowSum, ordinaryBitmapSum_eq,
    switchedPrimeIntervalTicks_eq_oddRange weight (by omega) (by omega)]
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
    · have bit := (switchedPrimeBitmap_testBit firstOdd firstLower covered (offset + i)).mpr ⟨index, prime⟩
      simp [number, prime, bit, Nat.add_comm i offset]
    · have bit : (switchedPrimeBitmap first depth).testBit (offset + i) = false := by
        rw [Bool.eq_false_iff]
        exact fun present => prime ((switchedPrimeBitmap_testBit firstOdd firstLower covered (offset + i)).mp present).2
      simp [number, prime, bit, Nat.add_comm i offset]
  · intro i _ inLower
    have notBelow : ¬ i < width := fun below => inLower (mem_range.mpr below)
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [notBelow]

#print axioms switchedPrimeIntervalTicks_eq_of_bitmapWindow

end UnifiedSievePilot
