import SwitchedBitmapCensus
import SwitchedPrimeSpacing
import SwitchedSpectralEnvelope

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

def switchedBitmapRootScale : ℕ := 10 ^ 8

private def bitmapTangentIndex (upper p : ℕ) : ℕ := max 4 (
  if 16 * upper ≤ 20 * p then 4 else
  if 16 * upper ≤ 30 * p then 5 else
  if 16 * upper ≤ 48 * p then 6 else
  if 16 * upper ≤ 96 * p then 8 else
  if 16 * upper ≤ 192 * p then 12 else
  if 16 * upper ≤ 384 * p then 16 else
  if 16 * upper ≤ 768 * p then 24 else
  if 16 * upper ≤ 1536 * p then 32 else
  if 16 * upper ≤ 3072 * p then 48 else
  if 16 * upper ≤ 6144 * p then 64 else
  if 16 * upper ≤ 12288 * p then 96 else
  if 16 * upper ≤ 24576 * p then 128 else
  if 16 * upper ≤ 49152 * p then 192 else
  256)

/-- Integer ticks for a positive rational tangent to the square root. The
choice of tangent affects sharpness, while every positive choice is valid. -/
def switchedBitmapSpacingTicks (upper p : ℕ) : ℕ :=
  let t := bitmapTangentIndex upper p
  let numerator := p * (t - 4) ^ 2 + 16 * (upper - p)
  let denominator := 8 * p * t
  (switchedBitmapRootScale * numerator + denominator - 1) / denominator

set_option maxHeartbeats 1000000 in
theorem switchedBitmapSpacingTicks_spec {upper p : ℕ} (pPositive : 0 < p) (below : p ≤ upper) :
    √((upper : ℝ) / p) - 1 ≤ (switchedBitmapSpacingTicks upper p : ℝ) / switchedBitmapRootScale := by
  let t := bitmapTangentIndex upper p
  let numerator := p * (t - 4) ^ 2 + 16 * (upper - p)
  let denominator := 8 * p * t
  have tLower : 4 ≤ t := le_max_left _ _
  have tPositive : 0 < t := by omega
  have denPositive : 0 < denominator := by dsimp [denominator]; positivity
  have dR : (0 : ℝ) < denominator := Nat.cast_pos.mpr denPositive
  have pR : (0 : ℝ) < p := Nat.cast_pos.mpr pPositive
  have scaleR : (0 : ℝ) < switchedBitmapRootScale := by norm_num [switchedBitmapRootScale]
  have radicand : 0 ≤ (upper : ℝ) / p := by positivity
  have tangent : (√((upper : ℝ) / p) - 1) * ((t : ℝ) / 2) ≤
      (upper : ℝ) / p + ((t : ℝ) / 4) ^ 2 - (t : ℝ) / 2 := by
    nlinarith only [sq_nonneg (√((upper : ℝ) / p) - (t : ℝ) / 4), Real.sq_sqrt radicand]
  have realBound : √((upper : ℝ) / p) - 1 ≤ (numerator : ℝ) / denominator := by
    apply (le_div_iff₀ dR).mpr
    calc
      _ = ((√((upper : ℝ) / p) - 1) * ((t : ℝ) / 2)) * (16 * (p : ℝ)) := by
        dsimp only [denominator]
        push_cast
        ring
      _ ≤ ((upper : ℝ) / p + ((t : ℝ) / 4) ^ 2 - (t : ℝ) / 2) * (16 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right tangent (by positivity)
      _ = _ := by
        dsimp only [numerator]
        push_cast [Nat.cast_sub tLower, Nat.cast_sub below]
        field_simp [pR.ne']
        <;> ring
  have rounded := switchedCeilDivide_spec (switchedBitmapRootScale * numerator) denominator denPositive
  change switchedBitmapRootScale * numerator ≤ switchedBitmapSpacingTicks upper p * denominator at rounded
  have divided : (switchedBitmapRootScale : ℝ) * (numerator : ℝ) / denominator ≤
      (switchedBitmapSpacingTicks upper p : ℝ) := by
    apply (div_le_iff₀ dR).mpr
    exact_mod_cast rounded
  refine realBound.trans ((le_div_iff₀ scaleR).mpr ?_)
  calc
    _ = (switchedBitmapRootScale : ℝ) * (numerator : ℝ) / denominator := by ring
    _ ≤ _ := divided

/-- Connect a checked bitmap numerator to the actual residue spacing.
The certificate may cover a wider interval than the physical short window. -/
theorem switchedBitmap_spacing_le {inputs : Finset ℕ} {start upper ticks conductor : ℕ}
    (odd : Odd conductor)
    (support : ∀ p ∈ inputs, p.Prime ∧ Odd p ∧ start < p ∧ p ≤ upper)
    (certificate : ordinaryPrimeIntervalTicks (switchedBitmapSpacingTicks upper) start upper = ticks) :
    (conductor : ℝ) * (∑ p ∈ inputs, ∑ q ∈ inputs,
      if p ≠ q ∧ (conductor : ℤ) ∣ (q : ℤ) - p then 1 / √(p : ℝ) * (1 / √(q : ℝ)) else 0) ≤
      2 * (ticks : ℝ) / switchedBitmapRootScale := by
  have progression := switchedSpacing_shortPairSum_le (upper := upper) inputs odd (fun p member => by
    obtain ⟨prime, pOdd, _, pBelow⟩ := support p member
    exact ⟨prime.pos, pOdd, pBelow⟩)
  have includes : inputs ⊆ (Ioc start upper).filter Nat.Prime := by
    intro p member
    obtain ⟨prime, _, above, below⟩ := support p member
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨above, below⟩, prime⟩
  have bound : (∑ p ∈ inputs, (√((upper : ℝ) / p) - 1)) ≤ (ticks : ℝ) / switchedBitmapRootScale := by
    calc
      _ ≤ ∑ p ∈ inputs, (switchedBitmapSpacingTicks upper p : ℝ) / switchedBitmapRootScale :=
        sum_le_sum fun p member => switchedBitmapSpacingTicks_spec (support p member).1.pos (support p member).2.2.2
      _ ≤ ∑ p ∈ (Ioc start upper).filter Nat.Prime,
          (switchedBitmapSpacingTicks upper p : ℝ) / switchedBitmapRootScale :=
        sum_le_sum_of_subset_of_nonneg includes (fun p _ _ => by positivity)
      _ = _ := by
        rw [← sum_div, ← Nat.cast_sum]
        change (ordinaryPrimeIntervalTicks (switchedBitmapSpacingTicks upper) start upper : ℝ) / _ = _
        rw [certificate]
  exact (progression.trans (mul_le_mul_of_nonneg_left bound (by norm_num))).trans_eq (by ring)

theorem switchedBitmap_harmonic_le {inputs : Finset ℕ} {start upper ticks : ℕ}
    (support : ∀ p ∈ inputs, p.Prime ∧ start < p ∧ p ≤ upper)
    (certificate : ordinaryPrimeIntervalTicks ordinaryReciprocalTicks start upper = ticks) :
    (∑ p ∈ inputs, (1 : ℝ) / p) ≤ (ticks : ℝ) / markedReciprocalScale := by
  have includes : inputs ⊆ (Ioc start upper).filter Nat.Prime := by
    intro p member
    obtain ⟨prime, above, below⟩ := support p member
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨above, below⟩, prime⟩
  calc
    _ ≤ ∑ p ∈ inputs, 1 / ((p : ℝ) - 1) := by
      apply sum_le_sum
      intro p member
      have above : (1 : ℝ) < p := by exact_mod_cast (support p member).1.one_lt
      exact one_div_le_one_div_of_le (sub_pos.mpr above) (sub_le_self _ zero_le_one)
    _ ≤ ∑ p ∈ (Ioc start upper).filter Nat.Prime, 1 / ((p : ℝ) - 1) := by
      apply sum_le_sum_of_subset_of_nonneg includes
      intro p member _
      have pAbove : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp member).2.one_le
      exact div_nonneg zero_le_one (sub_nonneg.mpr pAbove)
    _ ≤ _ := ordinaryPrimeInterval_harmonic certificate

#print axioms switchedBitmap_spacing_le
#print axioms switchedBitmap_harmonic_le

end UnifiedSievePilot
