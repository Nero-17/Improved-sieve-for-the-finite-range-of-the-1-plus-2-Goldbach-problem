import SprintCentralOrdinarySingletonActualStructure
import SprintCentralOrdinarySingletonActualScalar
import SprintTailDistributionLastPrimeData
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

private theorem centralLate_body_small_charge {r child : ℕ} (prime : r.Prime)
    (eleven : 11 ≤ r) (small : r < 19) (childOrder : child < r)
    (childPrime : child = 1 ∨ child.Prime ∧ 11 ≤ child) :
    ((r * child : ℕ) : ℝ) ≤ exp ((tailLastPrimeLabel r : ℝ) - 2.9) := by
  have possibilities : r = 11 ∨ r = 13 ∨ r = 17 := by interval_cases r <;> norm_num at prime <;> norm_num
  rcases possibilities with rfl | rfl | rfl
  · have one : child = 1 := by rcases childPrime with h | h <;> omega
    subst child
    have logBound := (ordinaryRationalLog_sound (input := 11) (scale := 3) (by decide) 10).2
    have cert : ((ordinaryRationalLog 11 3 10).2 : ℝ) ≤ 2.4 := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (ordinaryRationalLog 11 3 10).2 ≤ (2.4 : ℚ) by decide +kernel)
    have charge : (5.3 : ℝ) ≤ (tailLastPrimeLabel 11 : ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (5.3 : ℚ) ≤ tailLastPrimeLabel 11 by decide +kernel)
    norm_num only [Nat.mul_one, Nat.cast_ofNat]
    exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 11)).mp (by linarith only [logBound.trans cert, charge])
  · have atMost : child ≤ 11 := by
      rcases childPrime with h | ⟨p, ge⟩
      · omega
      · have notTwelve : child ≠ 12 := by rintro rfl; norm_num at p
        omega
    have logBound := (ordinaryRationalLog_sound (input := 143) (scale := 7) (by decide) 10).2
    have cert : ((ordinaryRationalLog 143 7 10).2 : ℝ) ≤ 4.97 := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (ordinaryRationalLog 143 7 10).2 ≤ (4.97 : ℚ) by decide +kernel)
    have charge : (7.87 : ℝ) ≤ (tailLastPrimeLabel 13 : ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (7.87 : ℚ) ≤ tailLastPrimeLabel 13 by decide +kernel)
    have bound : ((13 * child : ℕ) : ℝ) ≤ 143 := by exact_mod_cast Nat.mul_le_mul_left 13 atMost
    exact bound.trans ((log_le_iff_le_exp (by norm_num : (0 : ℝ) < 143)).mp
      (by linarith only [logBound.trans cert, charge]))
  · have atMost : child ≤ 13 := by
      rcases childPrime with h | ⟨p, ge⟩
      · omega
      · by_contra h
        interval_cases child <;> norm_num at p
    have logBound := (ordinaryRationalLog_sound (input := 221) (scale := 7) (by decide) 10).2
    have cert : ((ordinaryRationalLog 221 7 10).2 : ℝ) ≤ 5.4 := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (ordinaryRationalLog 221 7 10).2 ≤ (5.4 : ℚ) by decide +kernel)
    have charge : (8.3 : ℝ) ≤ (tailLastPrimeLabel 17 : ℝ) := by
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (8.3 : ℚ) ≤ tailLastPrimeLabel 17 by decide +kernel)
    have bound : ((17 * child : ℕ) : ℝ) ≤ 221 := by exact_mod_cast Nat.mul_le_mul_left 17 atMost
    exact bound.trans ((log_le_iff_le_exp (by norm_num : (0 : ℝ) < 221)).mp
      (by linarith only [logBound.trans cert, charge]))

private theorem centralLate_exp_le_nineteen : exp (2.9 : ℝ) ≤ 19 := by
  have bound := (ordinaryRationalLog_sound (input := 19) (scale := 4) (by decide) 10).1
  have cert : (2.9 : ℝ) ≤ (ordinaryRationalLog 19 4 10).1 := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr (show (2.9 : ℚ) ≤ (ordinaryRationalLog 19 4 10).1 by decide +kernel)
  exact (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 19)).mp (cert.trans bound)

set_option maxHeartbeats 1500000 in
/-- Every actual terminal conductor's body, with or without the optional
child, leaves a uniform logarithmic allowance for its three head primes. -/
theorem centralLate_terminal_body [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (positiveMark : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    ∃ r ∈ centralSingletonCoordinates (log (N : ℝ)), ∃ earlier, block.1 = earlier ++ [r] ∧
      ∀ child, child = 1 ∨ child ∈ block.2 →
        ((mark * block.1.prod * child : ℕ) : ℝ) ≤ exp (centralSingletonEffective * log (N : ℝ) - 2.9) := by
  let length := log (N : ℝ)
  let coordinates := centralSingletonCoordinates length
  have cut : ∃ earlier r, block.1 = earlier ++ [r] ∧ True := by
    unfold tailDistributionPhysicalBlockList at member
    by_cases root : mark = 1
    · rw [ite_eq_left root] at member
      obtain ⟨earlier, r, split, _⟩ := centralOrdinary_lateBlock_cutoff lower positiveMark .lower sample unit member
      exact ⟨earlier, r, split, trivial⟩
    · rw [ite_eq_right root] at member
      obtain ⟨earlier, r, split, _⟩ := centralOrdinary_lateBlock_cutoff lower positiveMark .upper sample unit member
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
  have caps := centralOrdinary_latePhysicalFiber_cutoffs lower positiveMark sample unit before
  refine ⟨r, rMember, earlier, split, ?_⟩
  intro child eligible
  have info : child < r ∧ (child = 1 ∨ child.Prime ∧ 11 ≤ child) := by
    rcases eligible with rfl | childIn
    · exact ⟨by omega, Or.inl rfl⟩
    · have weak := (List.pairwise_append.mp ordered).2.2 r rIn child childIn
      have distinct := (List.nodup_append.mp unique).2.2 r rIn child childIn
      have inCoords := (mem_sort (fun (a b : ℕ) => a ≥ b)).mp (combined.subset (List.mem_append_right _ childIn))
      have facts := (mem_filter.mp inCoords).2
      have atLeast : 11 ≤ child := by by_contra h; interval_cases child <;> norm_num at facts
      exact ⟨lt_of_le_of_ne weak distinct.symm, Or.inr ⟨facts.2, atLeast⟩⟩
  have predecessorNonnegative : (0 : ℝ) ≤ (mark * earlier.prod : ℕ) := Nat.cast_nonneg _
  have factor : mark * block.1.prod * child = (mark * earlier.prod) * (r * child) := by
    simp only [split, List.prod_append, List.prod_cons, List.prod_nil, mul_one]; ring
  rw [factor, Nat.cast_mul]
  by_cases large : 19 ≤ r
  · have body := caps.2 (by omega : 13 ≤ r)
    have childReal : (child : ℝ) ≤ r := by exact_mod_cast info.1.le
    have rExp : exp (2.9 : ℝ) ≤ (r : ℝ) := centralLate_exp_le_nineteen.trans (by exact_mod_cast large)
    have tail : ((r * child : ℕ) : ℝ) ≤ (r : ℝ)^2 := by
      rw [Nat.cast_mul, pow_two]
      exact mul_le_mul_of_nonneg_left childReal rPos.le
    calc
      _ ≤ (exp (centralSingletonEffective * length) / (r : ℝ)^3) * (r : ℝ)^2 :=
        mul_le_mul body tail (Nat.cast_nonneg _) (by positivity)
      _ = exp (centralSingletonEffective * length) / (r : ℝ) := by field_simp [rPos.ne']
      _ ≤ exp (centralSingletonEffective * length) / exp 2.9 :=
        div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) rExp
      _ = _ := (exp_sub _ _).symm
  · have actual := centralLate_body_small_charge prime rLarge (lt_of_not_ge large) info.1 info.2
    have chargePos : 0 < (tailLastPrimeLabel r : ℝ) := by
      rw [tail_lastPrimeLabel_real]
      have good := ordinaryPrimeVolumeBefore_pos (r : ℝ)
      positivity
    have denominatorPos : 0 < 1 - sample r / ((r : ℝ) - 1) := by
      have rLarge' : (11 : ℝ) ≤ r := by exact_mod_cast rLarge
      exact sub_pos.mpr ((div_lt_one (by linarith only [rLarge'])).mpr (by linarith only [(unit r).2, rLarge']))
    have denominatorLe : 1 - sample r / ((r : ℝ) - 1) ≤ 1 := by
      have rLarge' : (11 : ℝ) ≤ r := by exact_mod_cast rLarge
      exact sub_le_self _ (div_nonneg (unit r).1 (by linarith only [rLarge']))
    have charge : (tailLastPrimeLabel r : ℝ) ≤ (tailLastPrimeLabel r : ℝ) / (1 - sample r / ((r : ℝ) - 1)) :=
      (le_div_iff₀ denominatorPos).mpr (mul_le_of_le_one_right chargePos.le denominatorLe)
    have weight : ((mark * earlier.prod : ℕ) : ℝ) ≤ exp (centralSingletonEffective * length - (tailLastPrimeLabel r : ℝ)) := by
      rw [tail_lastPrimeLabel_real] at charge ⊢
      exact caps.1.trans (exp_le_exp.mpr (sub_le_sub_left charge _))
    refine (mul_le_mul weight actual (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

#print axioms centralLate_terminal_body

end UnifiedSievePilot


