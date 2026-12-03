import SwitchedBudgetAssembly

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem central_two_pow_le_exp (power : ℕ) : (2 : ℝ) ^ power ≤ exp power := by
  calc
    _ ≤ exp 1 ^ power := pow_le_pow_left₀ (by norm_num)
      (by simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ)) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

theorem central_cutoff_gt_seventySeven {length : ℝ} (lower : 90 ≤ length) :
    (77 : ℝ) < exp ((3 / 32) * length) := by
  calc
    _ < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    _ ≤ exp 8 := central_two_pow_le_exp 8
    _ ≤ _ := exp_le_exp.mpr (by linarith only [lower])

theorem central_cutoff_le_switchedRadius {length : ℝ} (lower : 42.83 ≤ length) :
    exp ((3 / 32) * length) ≤ switchedRadius length := by
  have exponentialGap : exp ((3 / 32) * length) * 2 ≤ exp (-4 + 19 * length / 80) := by
    calc
      _ ≤ exp ((3 / 32) * length) * exp 1 :=
        mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ))
          (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith only [lower])
  let radialCorrection := exp ((length - 75) / 3)
  have correctionPositive : 0 < radialCorrection := exp_pos _
  have ratio : (1 / 2 : ℝ) ≤ (1 + radialCorrection) / (49 / 30 + radialCorrection) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [correctionPositive])
  calc
    _ ≤ exp (-4 + 19 * length / 80) * (1 / 2) := by linarith only [exponentialGap]
    _ ≤ _ := by
      unfold switchedRadius
      exact mul_le_mul_of_nonneg_left ratio (exp_pos _).le

private theorem central_switchedRadius_square_le {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (numberPositive : 0 < N) :
    (switchedRadius (log (N : ℝ))) ^ 2 ≤ N := by
  let length := log (N : ℝ)
  have correction : (1 + exp ((length - 75) / 3)) /
      (49 / 30 + exp ((length - 75) / 3)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have radiusBound : switchedRadius length ≤ exp (length / 2) := by
    unfold switchedRadius
    exact (mul_le_of_le_one_right (exp_pos _).le correction).trans
      (exp_le_exp.mpr (by dsimp [length]; linarith only [lengthPositive]))
  calc
    _ ≤ exp (length / 2) ^ 2 := pow_le_pow_left₀ (switchedRadius_pos _).le radiusBound _
    _ = exp length := by rw [← exp_nat_mul]; norm_num <;> ring
    _ = _ := exp_log (Nat.cast_pos.mpr numberPositive)

private theorem central_denseVolume (length : ℕ) :
    (∏ slot ∈ range length, (1 - 1 / ((slot : ℝ) + 2))) = 1 / ((length : ℝ) + 1) := by
  induction length with
  | zero => simp
  | succ length previous =>
    rw [prod_range_succ, previous, Nat.cast_succ]
    have first : (length : ℝ) + 1 ≠ 0 := by positivity
    have second : (length : ℝ) + 2 ≠ 0 := by positivity
    rw [show (length : ℝ) + 1 + 1 = (length : ℝ) + 2 by ring]
    field_simp [first, second]
    <;> ring

/-- Replacing the active primes by every integer above two gives a
telescoping volume. The weaker bound here suffices for tiny complements. -/
theorem central_sieve_scale_exponential_lower {N : ℕ}
    (cutoffLarge : 3 ≤ exp ((3 / 32 : ℝ) * log (N : ℝ))) (numberPositive : 0 < N) :
    exp ((29 / 32) * log (N : ℝ)) / 6 ≤ sieveScale N := by
  let cutoff := exp ((3 / 32 : ℝ) * log (N : ℝ))
  let floor := ⌊cutoff⌋₊
  let offset : ℕ ↪ ℕ := ⟨(· + 3), fun _ _ same => Nat.add_right_cancel same⟩
  let dense := (range (floor - 2)).map offset
  have cutoffPositive : 0 < cutoff := exp_pos _
  have threeLeFloor : 3 ≤ floor :=
    (Nat.le_floor_iff cutoffPositive.le).mpr (by exact_mod_cast cutoffLarge)
  have activeIncluded : sievePrimes N ⊆ dense := by
    intro p member
    obtain ⟨below, _, above, _⟩ := mem_filter.mp member
    have below' : p ≤ floor := Nat.le_of_lt_succ (mem_range.mp below)
    apply mem_map.mpr
    exact ⟨p - 3, mem_range.mpr (by omega), show p - 3 + 3 = p by omega⟩
  have aboveTwo (p : ℕ) (member : p ∈ dense) : (2 : ℝ) < p := by
    obtain ⟨slot, _, rfl⟩ := mem_map.mp member
    change (2 : ℝ) < ((slot + 3 : ℕ) : ℝ)
    exact_mod_cast (show (2 : ℕ) < slot + 3 by omega)
  have denseProduct :
      (∏ p ∈ dense, (1 - 1 / ((p : ℝ) - 1))) = 1 / (((floor - 2 : ℕ) : ℝ) + 1) := by
    unfold dense
    rw [prod_map, ← central_denseVolume]
    apply prod_congr rfl
    intro slot _
    change 1 - 1 / (((slot + 3 : ℕ) : ℝ) - 1) = 1 - 1 / ((slot : ℝ) + 2)
    push_cast
    ring_nf
  have denseLower : 1 / cutoff ≤ ∏ p ∈ dense, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [denseProduct]
    have floorLower : (2 : ℕ) ≤ floor := by omega
    have denominatorOrder : (((floor - 2 : ℕ) : ℝ) + 1) ≤ cutoff := by
      rw [Nat.cast_sub floorLower]
      have floorAtMost : (floor : ℝ) ≤ cutoff := Nat.floor_le cutoffPositive.le
      norm_num <;> linarith only [floorAtMost]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) denominatorOrder
  have volume :
      (∏ p ∈ dense, (1 - 1 / ((p : ℝ) - 1))) ≤
        ∏ p ∈ sievePrimes N, (1 - 1 / ((p : ℝ) - 1)) := by
    apply prod_le_prod_of_subset_of_le_one₀ activeIncluded
    · intro p member
      have greater := aboveTwo p member
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · intro p member _
      have greater := aboveTwo p member
      exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
  have exponentialScale : exp ((29 / 32) * log (N : ℝ)) / 6 = ((N : ℝ) / 6) * (1 / cutoff) := by
    have exponent : (29 / 32) * log (N : ℝ) = log (N : ℝ) - (3 / 32) * log (N : ℝ) := by ring
    rw [exponent, exp_sub, exp_log (Nat.cast_pos.mpr numberPositive)]
    change (N : ℝ) / cutoff / 6 = _
    ring
  rw [exponentialScale]
  exact mul_le_mul_of_nonneg_left (denseLower.trans volume) (by positivity)

theorem central_switched_small_complement {N : ℕ} (lower : 90 ≤ log (N : ℝ)) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    (∑ p ∈ (siftedPrimeInputs N).filter (· ≤ radius), quadraticPrimeWeight N p *
      revisedUpperTripleCharge (log (N : ℝ)) (N - p)) ≤ sieveScale N / (10 : ℝ) ^ 18 := by
  intro radius
  let length := log (N : ℝ)
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lower]
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at lengthPositive)
  have realPositive : (0 : ℝ) < N := Nat.cast_pos.mpr numberPositive
  have radiusSquared : (radius : ℝ) ^ 2 ≤ N := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg radius) (Nat.floor_le (switchedRadius_pos _).le) 2).trans
      (central_switchedRadius_square_le lengthPositive numberPositive)
  have radiusRatio : (radius : ℝ) ^ 2 / N ≤ 1 :=
    (div_le_one realPositive).mpr radiusSquared
  have exponentConstant : (90 : ℝ) * (10 : ℝ) ^ 18 ≤ exp 72 := by
    exact (show (90 : ℝ) * (10 : ℝ) ^ 18 ≤ (2 : ℝ) ^ (72 : ℕ) by norm_num).trans
      (central_two_pow_le_exp 72)
  have lengthBound : length ≤ 10 * exp (length / 10) := by
    linarith only [add_one_le_exp (length / 10)]
  have priceBound : (3 / 2 : ℝ) * length ≤ exp ((29 / 32) * length) / (6 * (10 : ℝ) ^ 18) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ((90 : ℝ) * (10 : ℝ) ^ 18) * exp (length / 10) := by
        have scaled := mul_le_mul_of_nonneg_left lengthBound (show (0 : ℝ) ≤ 9 * 10 ^ 18 by norm_num)
        linarith only [scaled]
      _ ≤ exp 72 * exp (length / 10) := mul_le_mul_of_nonneg_right exponentConstant (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by dsimp [length]; linarith only [lower])
  have scale := central_sieve_scale_exponential_lower
    ((show (3 : ℝ) ≤ 77 by norm_num).trans (central_cutoff_gt_seventySeven lower).le) numberPositive
  calc
    _ ≤ (3 / 2) * length * ((radius : ℝ) ^ 2 / N) := switchedSmallComplement_le numberPositive
    _ ≤ (3 / 2) * length := mul_le_of_le_one_right (by positivity) radiusRatio
    _ ≤ exp ((29 / 32) * length) / 6 / (10 : ℝ) ^ 18 := by
      simpa only [div_div] using priceBound
    _ ≤ _ := div_le_div_of_nonneg_right scale (by positivity)

#print axioms central_switched_small_complement

end

end UnifiedSievePilot
