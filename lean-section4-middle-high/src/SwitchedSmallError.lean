import RowAssembly
import SwitchedScoreProjection

namespace UnifiedSievePilot

open Real Finset

noncomputable section

private def fullShortPrimes : Finset ℕ :=
  (range 80).filter fun p => p.Prime ∧ 2 < p

private theorem fullShortPrimes_volume :
    (1 / 7 : ℝ) ≤ ∏ p ∈ fullShortPrimes, (1 - 1 / ((p : ℝ) - 1)) := by
  have exactVolume : (1 / 7 : ℚ) ≤ ∏ p ∈ fullShortPrimes, (1 - 1 / ((p : ℚ) - 1)) := by
    norm_num [fullShortPrimes, Finset.prod_filter, Finset.prod_range_succ]
  have realVolume := (Rat.cast_le (K := ℝ)).mpr exactVolume
  push_cast at realVolume
  exact realVolume

theorem pilotScale_large {N : ℕ} (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) :
    (2 : ℝ) ^ 46 / 42 ≤ sieveScale N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have realPositive : (0 : ℝ) < N := by exact_mod_cast positive
  have cutoff : exp ((3 / 32 : ℝ) * log (N : ℝ)) < 80 := by
    convert (switched_pilot_geometry left right).2.2.2 using 2 <;> ring
  have floorBelow : ⌊exp ((3 / 32 : ℝ) * log (N : ℝ))⌋₊ < 80 :=
    (Nat.floor_lt (exp_pos _).le).mpr cutoff
  have subset : sievePrimes N ⊆ fullShortPrimes := by
    intro p member
    obtain ⟨below, prime, above, _⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_le_of_lt (by have := mem_range.mp below; omega) floorBelow),
      prime, above⟩
  have volumeBound :
      (∏ p ∈ fullShortPrimes, (1 - 1 / ((p : ℝ) - 1))) ≤
        ∏ p ∈ sievePrimes N, (1 - 1 / ((p : ℝ) - 1)) := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀ subset
    · intro p member
      have above : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp member).2.2
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · intro p member _
      have above : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp member).2.2
      exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
  have lower : (2 : ℝ) ^ 46 ≤ N := by
    calc
      _ ≤ exp 1 ^ 46 := pow_le_pow_left₀ (by norm_num)
        (by simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ)) _
      _ = exp 46 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (log (N : ℝ)) := exp_le_exp.mpr (by linarith only [left])
      _ = _ := exp_log realPositive
  unfold sieveScale
  calc
    _ ≤ (N : ℝ) / 42 := div_le_div_of_nonneg_right lower (by norm_num)
    _ = ((N : ℝ) / 6) * (1 / 7) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fullShortPrimes_volume.trans volumeBound) (by positivity)

theorem switchedSmallComplement_pilot {N : ℕ} (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    (∑ p ∈ (siftedPrimeInputs N).filter (· ≤ radius), quadraticPrimeWeight N p *
      revisedUpperTripleCharge (log (N : ℝ)) (N - p)) ≤ sieveScale N / (10 : ℝ) ^ 18 := by
  intro radius
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have realPositive : (0 : ℝ) < N := by exact_mod_cast positive
  have radiusBound : (radius : ℝ) ≤ 731 :=
    (Nat.floor_le (switchedRadius_pos _).le).trans (switched_pilot_geometry left right).2.1.le
  have size : (2 : ℝ) ^ 46 ≤ N := by
    calc
      _ ≤ exp 1 ^ 46 := pow_le_pow_left₀ (by norm_num)
        (by simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ)) _
      _ = exp 46 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (log (N : ℝ)) := exp_le_exp.mpr (by linarith only [left])
      _ = _ := exp_log realPositive
  have volume := pilotScale_large left right
  calc
    _ ≤ (3 / 2) * log (N : ℝ) * ((radius : ℝ) ^ 2 / N) := switchedSmallComplement_le positive
    _ ≤ (3 / 2) * 47 * (731 ^ 2 / (2 : ℝ) ^ 46) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [right]) (by norm_num))
      · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) radiusBound _) realPositive.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) size)
      · positivity
      · norm_num
    _ ≤ ((2 : ℝ) ^ 46 / 42) / (10 : ℝ) ^ 18 := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right volume (by positivity)

#print axioms switchedSmallComplement_pilot

end

end UnifiedSievePilot
