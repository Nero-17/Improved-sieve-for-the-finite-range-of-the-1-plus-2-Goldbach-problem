import SprintCentralTerminalTheta
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

private theorem centralOrdinary_theta_prime_window {left right : ℝ} (ordered : left ≤ right) :
    (∑ p ∈ (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, log (p : ℝ)) =
      Chebyshev.theta right - Chebyshev.theta left := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  have part : (Icc 0 ⌊left⌋₊).filter Nat.Prime ⊆ (Icc 0 ⌊right⌋₊).filter Nat.Prime := by
    intro p member
    obtain ⟨range, prime⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp range).1, (mem_Icc.mp range).2.trans (Nat.floor_mono ordered)⟩, prime⟩
  have difference : (Icc 0 ⌊right⌋₊).filter Nat.Prime \ (Icc 0 ⌊left⌋₊).filter Nat.Prime =
      (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime := by
    ext p
    by_cases prime : p.Prime <;> simp [prime, and_comm, not_le]
  have split := sum_sdiff (f := fun p : ℕ => log (p : ℝ)) part
  rw [difference] at split
  linarith only [split]

private theorem centralOrdinary_exp_oneHalf_le_five : exp (3 / 2 : ℝ) ≤ 5 := by
  have estimate := (ordinaryRationalExp_sound (argument := (3 / 2 : ℚ)) (scale := 2) (terms := 8)
    (by norm_num) (by norm_num) (by decide) (by decide)).2
  norm_num [ordinaryRationalExp, sum_range_succ, Nat.factorial] at estimate
  linarith only [estimate]

/-- The quantitative prime-window count used in the marked Rosser AP
charge, at all possible central marking thresholds. -/
theorem centralOrdinary_primeWindow_count_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (leftLarge : 4500 ≤ left) (ordered : left ≤ right) :
    ((((Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime).card : ℕ) : ℝ) ≤ right / log left := by
  have leftPositive : 0 < left := by linarith only [leftLarge]
  have logLeft : 0 < log left := log_pos (by linarith only [leftLarge])
  have logRight : 0 < log right := logLeft.trans_le (log_le_log leftPositive ordered)
  by_cases wide : log left + 1.5 ≤ log right
  · have subset : (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime ⊆ (Icc 0 ⌊right⌋₊).filter Nat.Prime := by
      intro p member
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp (mem_filter.mp member).1).2⟩,
        (mem_filter.mp member).2⟩
    have polynomial : log left * (log right + 1.5) ≤ log right ^ 2 := by
      have first := mul_le_mul_of_nonneg_right (show log left ≤ log right by linarith only [wide])
        (by norm_num : (0 : ℝ) ≤ 1.5)
      have second := mul_le_mul_of_nonneg_left wide logRight.le
      nlinarith only [first, second, logLeft.le]
    have scalar : (1 + 1.5 / log right) / log right ≤ 1 / log left := by
      rw [show (1 + 1.5 / log right) / log right = (log right + 1.5) / log right ^ 2 by
        field_simp [logRight.ne']]
      apply (div_le_div_iff₀ (sq_pos_of_pos logRight) logLeft).mpr
      nlinarith only [polynomial]
    refine ((Nat.cast_le.mpr (card_le_card subset)).trans (sprintCentralPrimeCount_upper
      (show (4000 : ℝ) ≤ right by linarith only [leftLarge, ordered]))).trans ?_
    calc
      _ = right * ((1 + 1.5 / log right) / log right) := by ring
      _ ≤ right * (1 / log left) := mul_le_mul_of_nonneg_left scalar (leftPositive.le.trans ordered)
      _ = _ := by ring
  · have rightPositive := leftPositive.trans_le ordered
    have ratio : right / left ≤ exp (3 / 2 : ℝ) := by
      apply (log_le_iff_le_exp (div_pos rightPositive leftPositive)).mp
      rw [log_div rightPositive.ne' leftPositive.ne']
      linarith only [lt_of_not_ge wide]
    have rightNear : right ≤ 5 * left := (div_le_iff₀ leftPositive).mp (ratio.trans centralOrdinary_exp_oneHalf_le_five)
    have rightLarge := leftLarge.trans ordered
    have thetaLeft := (sprintCentralTerminal_theta_bounds leftLarge).1
    have thetaRight := (sprintCentralTerminal_theta_bounds rightLarge).2
    have short : Chebyshev.theta right - Chebyshev.theta left ≤ right := by
      linarith only [thetaLeft, thetaRight, rightNear, leftPositive.le]
    have terms := sum_le_sum (s := (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime)
      (f := fun _ => log left) (g := fun p : ℕ => log (p : ℝ)) (fun p member =>
        log_le_log leftPositive ((Nat.floor_lt leftPositive.le).mp
          (mem_Ioc.mp (mem_filter.mp member).1).1).le)
    rw [sum_const, nsmul_eq_mul, centralOrdinary_theta_prime_window ordered] at terms
    exact (le_div_iff₀ logLeft).mpr (terms.trans short)

#print axioms centralOrdinary_primeWindow_count_le

end
end UnifiedSievePilot
