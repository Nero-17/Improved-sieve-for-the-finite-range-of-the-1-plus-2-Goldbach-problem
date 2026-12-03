import SprintTailBaseHighRadius
import OrdinaryTerminalWheel

namespace UnifiedSievePilot

open Real Finset
open scoped Classical

noncomputable section

private theorem exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ exp 1 := by
  have lower := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at lower
  exact lower

private theorem exp_integer_lower (power : ℕ) : (8 / 3 : ℝ) ^ power ≤ exp (power : ℝ) := by
  have bound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 3) exp_one_ge_eight_thirds power
  rwa [← exp_nat_mul, mul_one] at bound

/-- At the analytic tail the physical radius is already large enough
that the wheel counting remainder can be bounded linearly. -/
theorem sprintTailOrdinarySquareRadius_large {length : ℝ} {mark : ℕ} (minimum : 280 ≤ length)
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * length)) :
    (1000000 : ℝ) ≤ sprintTailOrdinarySquareRadius length mark := by
  have lengthPositive : 0 < length := by linarith only [minimum]
  have markLog := log_le_log (Nat.cast_pos.mpr markPositive) markUpper
  rw [log_exp] at markLog
  have expBound : (32 : ℝ) ≤ exp (7 / 2) := by
    have lower := Real.sum_le_exp_of_nonneg (x := 7 / 2) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at lower
    linarith only [lower]
  have lengthLog : log length ≤ length / 32 + 5 / 2 := by
    have log32 := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 32)).mpr expBound
    have bound := log_le_sub_one_of_pos (div_pos lengthPositive (by norm_num : (0 : ℝ) < 32))
    rw [log_div lengthPositive.ne' (by norm_num)] at bound
    linarith only [log32, bound]
  have logRadius : log (sprintTailOrdinarySquareRadius length mark) =
      log 1.46 + length / 4 - log (mark : ℝ) / 2 - log length / 2 := by
    unfold sprintTailOrdinarySquareRadius
    rw [log_div (by positivity) (sqrt_pos.mpr lengthPositive).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_sqrt lengthPositive.le]
    ring
  have fifteen : 15 ≤ log (sprintTailOrdinarySquareRadius length mark) := by
    linarith only [minimum, markLog, lengthLog, logRadius, log_nonneg (show (1 : ℝ) ≤ 1.46 by norm_num)]
  have radiusPositive : 0 < sprintTailOrdinarySquareRadius length mark := by
    unfold sprintTailOrdinarySquareRadius
    positivity
  calc
    _ ≤ (8 / 3 : ℝ)^15 := by norm_num
    _ ≤ exp 15 := by simpa using exp_integer_lower 15
    _ ≤ _ := by rw [← exp_log radiusPositive]; exact exp_le_exp.mpr fifteen

private def primeSquaredHead : Finset ℕ := (range 420).filter fun p => p.Prime ∧ 5 < p

private theorem primeSquaredHead_upper : (∑ p ∈ primeSquaredHead, (1 : ℝ) / (p : ℝ)^2) ≤ 0.05291 := by
  have exact : (∑ p ∈ primeSquaredHead, (1 : ℚ) / (p : ℚ)^2) ≤ (5291 / 100000 : ℚ) := by
    decide +kernel
  have casted := (Rat.cast_le (K := ℝ)).mpr exact
  push_cast at casted
  norm_num at casted ⊢
  exact casted

/-- Directed bound for any finite prime set above the 3 and 5 head. -/
theorem sprintTail_primeInverseSquare_le {primes : Finset ℕ} (prime : ∀ p ∈ primes, p.Prime ∧ 5 < p) :
    (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^2) ≤ 0.054 := by
  have initial : primes.filter (fun p => p < 420) ⊆ primeSquaredHead := by
    intro p member
    obtain ⟨original, below⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_range.mpr below, prime p original⟩
  have initialBound := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)^2)
    initial (fun _ _ _ => by positivity)).trans primeSquaredHead_upper
  have tailBound := terminalWheelInverseSquare_le (floor := 1) (primes.filter (fun p => ¬p < 420))
    (by decide) (fun p member => (Nat.le_div_iff_mul_le (by decide)).mpr (le_of_not_gt (mem_filter.mp member).2))
    (fun p member => (prime p (mem_filter.mp member).1).1.coprime_iff_not_dvd.mpr (fun divides =>
      (mem_filter.mp member).2 ((Nat.le_of_dvd (by decide : 0 < 210) divides).trans_lt (by decide))))
  rw [← sum_filter_add_sum_filter_not primes (fun p => p < 420) (fun p => (1 : ℝ) / (p : ℝ)^2)]
  simp only [Nat.cast_one, mul_one] at tailBound
  linarith only [initialBound, tailBound]

theorem sprintTail_log_le_radius_tangent {radius : ℝ} (positive : 0 < radius) :
    log radius ≤ radius / 100000 + 11 := by
  have fixed : (100000 : ℝ) ≤ exp 12 := by
    refine (show (100000 : ℝ) ≤ (8 / 3 : ℝ) ^ 12 by norm_num).trans ?_
    simpa using exp_integer_lower 12
  have logUpper := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 100000)).mpr fixed
  have tangent := log_le_sub_one_of_pos (div_pos positive (by norm_num : (0 : ℝ) < 100000))
  rw [log_div positive.ne' (by norm_num)] at tangent
  linarith only [tangent, logUpper]

theorem sprintTailOrdinarySquareRadius_logStrong {length : ℝ} {mark : ℕ} (minimum : 280 ≤ length)
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * length)) :
    (19.5 : ℝ) ≤ log (sprintTailOrdinarySquareRadius length mark) := by
  have lengthPositive : 0 < length := by linarith only [minimum]
  have markLog := log_le_log (Nat.cast_pos.mpr markPositive) markUpper
  rw [log_exp] at markLog
  have fixed : (280 : ℝ) ≤ exp 6 := by
    refine (show (280 : ℝ) ≤ (8 / 3 : ℝ)^6 by norm_num).trans ?_
    simpa using exp_integer_lower 6
  have lengthLog : log length ≤ 6 + (length - 280) / 280 := by
    have log280 := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 280)).mpr fixed
    have tangent := log_le_sub_one_of_pos (div_pos lengthPositive (by norm_num : (0 : ℝ) < 280))
    rw [log_div lengthPositive.ne' (by norm_num)] at tangent
    linarith only [tangent, log280]
  have logRadius : log (sprintTailOrdinarySquareRadius length mark) =
      log 1.46 + length / 4 - log (mark : ℝ) / 2 - log length / 2 := by
    unfold sprintTailOrdinarySquareRadius
    rw [log_div (by positivity) (sqrt_pos.mpr lengthPositive).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_sqrt lengthPositive.le]
    ring
  linarith only [logRadius, markLog, lengthLog, minimum,
    log_nonneg (show (1 : ℝ) ≤ 1.46 by norm_num)]

#print axioms sprintTailOrdinarySquareRadius_large
#print axioms sprintTail_primeInverseSquare_le

end

end UnifiedSievePilot
