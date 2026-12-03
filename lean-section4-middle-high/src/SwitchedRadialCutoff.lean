import SwitchedRadialFrozenKernel
import SwitchedRadialLogTicks
import SwitchedPrimeJump

namespace UnifiedSievePilot

open Finset Real

noncomputable section

theorem switchedRadial_cutoff79_position :
    (3 / 32 : ℝ) * 46.43 < log (79 : ℝ) ∧ log (79 : ℝ) ≤ (3 / 32 : ℝ) * 46.67 := by
  obtain ⟨low, high⟩ := ordinaryRationalLog_sound (input := 79) (scale := 6) (by decide) 10
  have loCheck : (4.36 : ℚ) ≤ (ordinaryRationalLog 79 6 10).1 := by decide +kernel
  have hiCheck : (ordinaryRationalLog 79 6 10).2 ≤ (4.37 : ℚ) := by decide +kernel
  have loReal : (4.36 : ℝ) ≤ ((ordinaryRationalLog 79 6 10).1 : ℝ) := by
    have comparison := (Rat.cast_le (K := ℝ)).mpr loCheck
    norm_num at comparison ⊢
    exact comparison
  have hiReal : ((ordinaryRationalLog 79 6 10).2 : ℝ) ≤ (4.37 : ℝ) := by
    have comparison := (Rat.cast_le (K := ℝ)).mpr hiCheck
    norm_num at comparison ⊢
    exact comparison
  exact ⟨(by norm_num : (3 / 32 : ℝ) * 46.43 < 4.36).trans_le (loReal.trans low),
    high.trans (hiReal.trans (by norm_num))⟩

theorem switchedRadial_left_cutoff_floor :
    (77 : ℝ) ≤ exp ((3 / 32 : ℝ) * 46.43) ∧ exp ((3 / 32 : ℝ) * 46.43) < 79 := by
  have lower := (switched_pilot_geometry (length := 46.43) le_rfl (by norm_num)).2.2.1.le
  have smaller : exp ((3 / 32 : ℝ) * 46.43) < exp (log (79 : ℝ)) :=
    exp_lt_exp.mpr switchedRadial_cutoff79_position.1
  rw [exp_log (by norm_num : (0 : ℝ) < 79)] at smaller
  refine ⟨?_, smaller⟩
  convert lower using 2 <;> ring

/-- Removing the genuinely crossing prime 79 pays for its exact local
normalizer, whenever the numerator lies within the certificate's range. -/
theorem switchedRadial_79_price_le_before {volume before after : ℝ}
    (volumePositive : 0 < volume)
    (numerator : before ≤ 0.24175)
    (discarded : switchedRadialFrozenKernel 46.67 (log 79) / 79 ≤ before - after) :
    after / (volume * (77 / 78)) ≤ before / volume := by
  have paid := switchedRadial_pay_cutoff_79 switchedRadial_cutoff79_position.2
  have actual : before ≤ ((79 : ℝ) - 1) / 79 * switchedRadialFrozenKernel 46.67 (log 79) := by
    have comparison := numerator.trans ((by norm_num : (0.24175 : ℝ) ≤ 0.2429).trans paid)
    norm_num at comparison ⊢
    exact comparison
  have result :=
    switchedNormalizedPrice_le_before_jump (p := 79) (by decide) volumePositive discarded actual
  norm_num at result ⊢
  exact result

theorem switchedRadial_full_volume73_lower :
    (0.16682108459 : ℝ) ≤ switchedPrimeVolume 1 73 := by
  let support := (range 74).filter fun p => p.Prime ∧ 2 < p
  have setEq : switchedPrimeSupport 1 73 = support := by
    have h : (⌊(73 : ℝ)⌋₊ : ℕ) = 73 := by norm_num
    ext p
    unfold switchedPrimeSupport
    rw [h]
    constructor
    · rintro hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1⟩
    · intro hp
      obtain ⟨within, prime, large⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨within, prime, large, prime.not_dvd_one⟩
  have checked : (0.16682108459 : ℚ) ≤ ∏ p ∈ support, (1 - 1 / ((p : ℚ) - 1)) := by
    norm_num [support, Finset.prod_filter, Finset.prod_range_succ]
  have realClaim := (Rat.cast_le (K := ℝ)).mpr checked
  push_cast at realClaim
  rw [switchedPrimeVolume, setEq]
  norm_num at realClaim ⊢
  exact realClaim

/-- The explicit rounded price allowed by the compensated 79-cutoff route. -/
theorem switchedRadial_normalized_price {numerator volume selberg : ℝ}
    (numeratorNonnegative : 0 ≤ numerator) (numeratorUpper : numerator ≤ 0.24175)
    (volumeLower : 0.16682108459 ≤ volume) (selbergLower : 2.14905 ≤ selberg) :
    (5 / 16 : ℝ) * numerator / (selberg * volume) ≤ 0.210727 := by
  have denominator : (2.14905 : ℝ) * 0.16682108459 ≤ selberg * volume :=
    mul_le_mul selbergLower volumeLower (by norm_num) ((by norm_num : (0 : ℝ) ≤ 2.14905).trans selbergLower)
  calc
    _ ≤ (5 / 16 : ℝ) * numerator / ((2.14905 : ℝ) * 0.16682108459) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) denominator
    _ ≤ (5 / 16 : ℝ) * 0.24175 / ((2.14905 : ℝ) * 0.16682108459) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left numeratorUpper (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

#print axioms switchedRadial_79_price_le_before
#print axioms switchedRadial_normalized_price
#print axioms switchedRadial_full_volume73_lower

end
end UnifiedSievePilot
