import SprintTailDistributionReciprocals

namespace UnifiedSievePilot

open Finset Real ChenSections

private theorem tailLastPrimeReciprocalPrefix_mono : Monotone tailLastPrimeReciprocalPrefix := by
  intro a b ab
  unfold tailLastPrimeReciprocalPrefix
  apply sum_le_sum_of_subset_of_nonneg
  · intro p member
    exact mem_range.mpr ((mem_range.mp member).trans_le (Nat.succ_le_succ ab))
  · intro p _ _
    split <;> positivity

private theorem tail_reciprocal_anchor_slack :
    (0.261522 : ℝ) ≤ 0.261498 + (16 / 81) * exp (-(81 / 16)) := by
  have bound : exp (81 / 16 : ℝ) ≤ 3^6 := by
    calc
      _ ≤ exp (6 : ℝ) := exp_le_exp.mpr (by norm_num)
      _ = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have inversion := one_div_le_one_div_of_le (exp_pos _) bound
  simp only [one_div, ← exp_neg] at inversion
  norm_num at inversion
  linarith only [inversion]

/-- Freeze the physical harmonic predecessor sum at the left endpoint,
transporting the only remaining length dependence by a logarithmic shift. -/
theorem tail_actual_predecessor_harmonic_from [GeneralizedRiemannHypothesis] {length : ℝ} {r anchor : ℕ}
    (tail : 280 ≤ length) (last : 11 ≤ r) (lastOrder : anchor ≤ r)
    (physical : (r : ℝ) ≤ exp ((3 / 32) * length)) :
    (∑ p ∈ (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => r < p),
        1 / (p : ℝ)) ≤ tailHarmonicAt280 anchor + log (length / 280) := by
  have cap := tail_actual_predecessor_harmonic tail last physical
  have prefixOrder : (tailLastPrimeReciprocalPrefix anchor : ℝ) ≤ tailLastPrimeReciprocalPrefix r := by
    exact_mod_cast tailLastPrimeReciprocalPrefix_mono lastOrder
  have split : log ((3 / 32) * length) = log (105 / 4) + log (length / 280) := by
    have ratioPositive : 0 < length / 280 := by linarith only [tail]
    rw [← log_mul (by norm_num) ratioPositive.ne']
    congr 1
    ring
  unfold tailHarmonicAt280 tailHarmonicAnchor
  linarith only [cap, prefixOrder, split, tail_reciprocal_anchor_slack]

theorem tail_actual_predecessor_harmonic_le_small [GeneralizedRiemannHypothesis] {length : ℝ} {r : ℕ}
    (tail : 280 ≤ length) (last : 11 ≤ r)
    (physical : (r : ℝ) ≤ exp ((3 / 32) * length)) :
    (∑ p ∈ (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => r < p),
        1 / (p : ℝ)) ≤ 2.264 + log (length / 280) :=
  (tail_actual_predecessor_harmonic_from tail last last physical).trans
    (add_le_add_left tailHarmonicAt280_boxes.1.2 _)

theorem tail_actual_predecessor_harmonic_le_large [GeneralizedRiemannHypothesis] {length : ℝ} {r : ℕ}
    (tail : 280 ≤ length) (last : 251 ≤ r)
    (physical : (r : ℝ) ≤ exp ((3 / 32) * length)) :
    (∑ p ∈ (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => r < p),
        1 / (p : ℝ)) ≤ 1.547 + log (length / 280) :=
  (tail_actual_predecessor_harmonic_from tail (by omega) last physical).trans
    (add_le_add_left tailHarmonicAt280_boxes.2.2.2.2.2.2 _)

#print axioms tail_actual_predecessor_harmonic_le_large

end UnifiedSievePilot
