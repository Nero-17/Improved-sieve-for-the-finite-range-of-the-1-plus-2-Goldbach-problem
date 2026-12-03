import SprintCentralOrdinaryLateAPBody
import SprintCentralOrdinaryEarlyPhysicalFibers
import SprintCentralOrdinaryEarlyFrozenRate
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators
open private centralLate_body_small_charge centralLate_exp_le_nineteen from SprintCentralOrdinaryLateAPBody

private theorem centralEarlyAP_slope_cast : (centralEarlyTestedSlope : ℝ) = (19 / 40 : ℝ) / 0.9963 := by
  norm_num [centralEarlyTestedSlope]

private theorem centralEarly_exp_four_le : exp (4 : ℝ) ≤ 59 := by
  have enclosure := (ordinaryRationalLog_sound (input := 59) (scale := 5) (by decide) 10).1
  have rational : (4 : ℚ) ≤ (ordinaryRationalLog 59 5 10).1 := by decide +kernel
  have bound : (4 : ℝ) ≤ (ordinaryRationalLog 59 5 10).1 := by exact_mod_cast rational
  exact (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 59)).mp (bound.trans enclosure)

set_option maxHeartbeats 1500000 in
/-- Every actual terminal conductor's body, with or without the optional
child, leaves a uniform logarithmic allowance for its three head primes. -/
theorem centralEarly_terminal_body {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (positiveMark : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    ∃ r ∈ centralSingletonCoordinates (log (N : ℝ)), ∃ earlier, block.1 = earlier ++ [r] ∧
      ((mark * block.1.prod : ℕ) : ℝ) ≤ exp ((centralEarlyTestedSlope : ℝ) * log (N : ℝ) -
        (tailLastPrimeLabel r : ℝ) + log (r : ℝ)) ∧
      (∀ child, child = 1 ∨ child ∈ block.2 →
        ((mark * block.1.prod * child : ℕ) : ℝ) ≤
          exp ((centralEarlyTestedSlope : ℝ) * log (N : ℝ) - 2.9)) ∧
      (59 ≤ r → ∀ child, child = 1 ∨ child ∈ block.2 →
        ((mark * block.1.prod * child : ℕ) : ℝ) ≤
          exp ((centralEarlyTestedSlope : ℝ) * log (N : ℝ) - 4)) := by
  rw [centralEarlyAP_slope_cast]
  let length := log (N : ℝ)
  let coordinates := centralSingletonCoordinates length
  have cut : ∃ earlier r, block.1 = earlier ++ [r] ∧ True := by
    unfold tailDistributionPhysicalBlockList at member
    by_cases root : mark = 1
    · rw [ite_eq_left root] at member
      obtain ⟨earlier, r, split, _⟩ := centralOrdinary_initialBlock_cutoff lower upper positiveMark .lower sample unit member
      exact ⟨earlier, r, split, trivial⟩
    · rw [ite_eq_right root] at member
      obtain ⟨earlier, r, split, _⟩ := centralOrdinary_initialBlock_cutoff lower upper positiveMark .upper sample unit member
      exact ⟨earlier, r, split, trivial⟩
  obtain ⟨earlier, r, split, _⟩ := cut
  have last : block ∈ tailDistributionLastFiber N mark r sample := by
    apply mem_filter.mpr
    exact ⟨List.mem_toFinset.mpr member, by simp [split]⟩
  have before : earlier ∈ tailDistributionPreviousFiber N mark r sample :=
    mem_image.mpr ⟨block, last, by simp [split]⟩
  have rMember := (centralOrdinary_physicalFiber_structure before).1
  have prime := (mem_filter.mp rMember).2.2
  have above := (mem_filter.mp rMember).2.1
  have rLarge : 11 ≤ r := by by_contra h; interval_cases r <;> norm_num at prime
  have rPos : (0 : ℝ) < r := Nat.cast_pos.mpr prime.pos
  have rOne : (1 : ℝ) ≤ r := by exact_mod_cast prime.one_le
  have combined := (tail_rosserBlock_terminal_support _ member).2.1
  have ordered := (pairwise_sort coordinates (· ≥ ·)).sublist combined
  have unique := (sort_nodup coordinates (· ≥ ·)).sublist combined
  have rIn : r ∈ block.1 := by simp [split]
  have caps := centralOrdinary_earlyPhysicalFiber_cutoffs lower upper positiveMark sample unit before
  have chargePos : 0 < (tailLastPrimeLabel r : ℝ) := by
    rw [tail_lastPrimeLabel_real]
    have good := ordinaryPrimeVolumeBefore_pos (r : ℝ)
    positivity
  have rLargeReal : (11 : ℝ) ≤ r := by exact_mod_cast rLarge
  have denominatorPos : 0 < 1 - sample r / ((r : ℝ) - 1) :=
    sub_pos.mpr ((div_lt_one (by linarith only [rLargeReal])).mpr (by linarith only [(unit r).2, rLargeReal]))
  have denominatorLe : 1 - sample r / ((r : ℝ) - 1) ≤ 1 :=
    sub_le_self _ (div_nonneg (unit r).1 (by linarith only [rLargeReal]))
  have charge : (tailLastPrimeLabel r : ℝ) ≤ (tailLastPrimeLabel r : ℝ) / (1 - sample r / ((r : ℝ) - 1)) :=
    (le_div_iff₀ denominatorPos).mpr (mul_le_of_le_one_right chargePos.le denominatorLe)
  have weight : ((mark * earlier.prod : ℕ) : ℝ) ≤ exp (((19 / 40 : ℝ) / 0.9963) * length - (tailLastPrimeLabel r : ℝ)) := by
    rw [tail_lastPrimeLabel_real] at charge ⊢
    exact caps.1.trans (exp_le_exp.mpr (sub_le_sub_left charge _))
  have fixed : ((mark * block.1.prod : ℕ) : ℝ) ≤
      exp (((19 / 40 : ℝ) / 0.9963) * length - (tailLastPrimeLabel r : ℝ) + log (r : ℝ)) := by
    rw [split, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, Nat.cast_mul, exp_add,
      exp_log rPos]
    exact mul_le_mul_of_nonneg_right weight rPos.le
  have order (child : ℕ) (eligible : child = 1 ∨ child ∈ block.2) :
      child < r ∧ (child = 1 ∨ child.Prime ∧ 11 ≤ child) := by
    rcases eligible with rfl | childIn
    · exact ⟨by omega, Or.inl rfl⟩
    · have weak := (List.pairwise_append.mp ordered).2.2 r rIn child childIn
      have distinct := (List.nodup_append.mp unique).2.2 r rIn child childIn
      have inCoords := (mem_sort (fun (a b : ℕ) => a ≥ b)).mp (combined.subset (List.mem_append_right _ childIn))
      have facts := (mem_filter.mp inCoords).2
      have atLeast : 11 ≤ child := by by_contra h; interval_cases child <;> norm_num at facts
      exact ⟨lt_of_le_of_ne weak distinct.symm, Or.inr ⟨facts.2, atLeast⟩⟩
  have predecessorNonnegative : (0 : ℝ) ≤ (mark * earlier.prod : ℕ) := Nat.cast_nonneg _
  have factor (child : ℕ) : mark * block.1.prod * child = (mark * earlier.prod) * (r * child) := by
    simp only [split, List.prod_append, List.prod_cons, List.prod_nil, mul_one]; ring
  have cubic (child : ℕ) (eligible : child = 1 ∨ child ∈ block.2) (large : 13 ≤ r)
      (gap : ℝ) (possible : exp gap ≤ (r : ℝ)) : ((mark * block.1.prod * child : ℕ) : ℝ) ≤
        exp (((19 / 40 : ℝ) / 0.9963) * length - gap) := by
    rw [factor, Nat.cast_mul]
    have childReal : (child : ℝ) ≤ r := by exact_mod_cast (order child eligible).1.le
    have tail : ((r * child : ℕ) : ℝ) ≤ (r : ℝ)^2 := by
      rw [Nat.cast_mul, pow_two]
      exact mul_le_mul_of_nonneg_left childReal rPos.le
    calc
      _ ≤ (exp (((19 / 40 : ℝ) / 0.9963) * length) / (r : ℝ)^3) * (r : ℝ)^2 :=
        mul_le_mul (caps.2 large) tail (Nat.cast_nonneg _) (by positivity)
      _ = exp (((19 / 40 : ℝ) / 0.9963) * length) / (r : ℝ) := by field_simp [rPos.ne']
      _ ≤ exp (((19 / 40 : ℝ) / 0.9963) * length) / exp gap :=
        div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) possible
      _ = _ := (exp_sub _ _).symm
  refine ⟨r, rMember, earlier, split, fixed, ?_, ?_⟩
  · intro child eligible
    by_cases large : 19 ≤ r
    · exact cubic child eligible (by omega) 2.9 (centralLate_exp_le_nineteen.trans (by exact_mod_cast large))
    · have info := order child eligible
      have actual := centralLate_body_small_charge prime rLarge (lt_of_not_ge large) info.1 info.2
      rw [factor, Nat.cast_mul]
      refine (mul_le_mul weight actual (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
  · intro large child eligible
    exact cubic child eligible (by omega) 4 (centralEarly_exp_four_le.trans (by exact_mod_cast large))

#print axioms centralEarly_terminal_body

end UnifiedSievePilot


