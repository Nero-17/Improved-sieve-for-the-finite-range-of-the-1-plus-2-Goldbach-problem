import SwitchedRadialPrincipal
import SwitchedNormalization

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem switchedRadialFullVolume_head_tail {cutoff : ℝ} (above : 7 ≤ cutoff) :
    switchedPrimeVolume 1 cutoff = ordinaryHeadVolume 1 *
      ∏ p ∈ ordinaryPrimePrefix ⌊cutoff⌋₊, switchedVirtualSurvival p := by
  have floorHead : 7 ≤ ⌊cutoff⌋₊ := (Nat.le_floor_iff (by linarith)).mpr above
  have disjoint : Disjoint ordinaryHeadPrimes (ordinaryPrimePrefix ⌊cutoff⌋₊) := by
    rw [Finset.disjoint_left]
    intro p head tail
    exact (not_lt_of_ge ((mem_ordinaryHeadPrimes_iff p).mp head).2.1) (mem_filter.mp tail).2.1
  have support : switchedPrimeSupport 1 cutoff = ordinaryHeadPrimes ∪ ordinaryPrimePrefix ⌊cutoff⌋₊ := by
    ext p
    rw [mem_union, mem_ordinaryHeadPrimes_iff]
    constructor
    · rintro member
      obtain ⟨within, prime, large, _⟩ := mem_filter.mp member
      by_cases small : p ≤ 7
      · exact Or.inl ⟨large, small, prime⟩
      · exact Or.inr (mem_filter.mpr ⟨within, by omega, prime⟩)
    · rintro (⟨large, small, prime⟩ | member)
      · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small.trans floorHead)),
          prime, large, prime.not_dvd_one⟩
      · obtain ⟨within, large, prime⟩ := mem_filter.mp member
        exact mem_filter.mpr ⟨within, prime, by omega, prime.not_dvd_one⟩
  unfold switchedPrimeVolume
  rw [support, prod_union disjoint]
  congr 1

private theorem switchedRadialHead_mono (N : ℕ) : ordinaryHeadVolume 1 ≤ ordinaryHeadVolume N := by
  unfold ordinaryHeadVolume
  apply Finset.prod_le_prod₀
  · intro p member
    have info := (mem_ordinaryHeadPrimes_iff p).mp member
    have large : (2 : ℝ) < p := by exact_mod_cast info.1
    simp only [ordinaryLocalDensity, info.1, info.2.2.not_dvd_one, not_false_eq_true, if_true,
      and_self, if_false, rootPrimeDensity]
    have bound := (div_le_iff₀ (show (0 : ℝ) < p - 1 by linarith)).mpr
      (show (1 : ℝ) ≤ 1 * (p - 1) by linarith)
    linarith only [bound]
  · intro p member
    have info := (mem_ordinaryHeadPrimes_iff p).mp member
    have large : (2 : ℝ) < p := by exact_mod_cast info.1
    by_cases divides : p ∣ N
    · simp only [ordinaryLocalDensity, info.1, info.2.2.not_dvd_one, not_false_eq_true, if_true,
        and_self, divides, not_true_eq_false, if_false, and_false, sub_zero, rootPrimeDensity]
      exact sub_le_self _ (one_div_nonneg.mpr (by linarith))
    · simp [ordinaryLocalDensity, info.1, info.2.2.not_dvd_one, divides]

private theorem switchedRadialFullHeadValue : ordinaryHeadVolume 1 = (5 / 16 : ℝ) := by
  norm_num [ordinaryHeadVolume, ordinaryHeadPrimes, ordinaryLocalDensity, rootPrimeDensity, Finset.prod_insert]

theorem switchedRadialAllActiveTailVolume_eq {N : ℕ}
    (lower : 46.43 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 46.67) :
    (5 / 16 : ℝ) * switchedAllActiveTailVolume N =
      switchedPrimeVolume 1 73 *
        (if log (79 : ℝ) ≤ (3 / 32) * log (N : ℝ) then (77 : ℝ) / 78 else 1) := by
  let length := log (N : ℝ)
  let cutoff := exp ((3 / 32) * length)
  let volume := switchedPrimeVolume 1 73
  let factor := if log (79 : ℝ) ≤ (3 / 32) * length then (77 : ℝ) / 78 else 1
  have geom := switched_pilot_geometry lower upper
  have cutoffLower : (77 : ℝ) < cutoff := by
    dsimp [cutoff, length]
    convert geom.2.2.1 using 2 <;> ring
  have cutoffUpper : cutoff < (80 : ℝ) := by
    dsimp [cutoff, length]
    convert geom.2.2.2 using 2 <;> ring
  have onlyJump (p : ℕ) (prime : p.Prime) (below : (p : ℝ) ≤ cutoff) (after : (73 : ℝ) < p) : p = 79 := by
    have belowInt : p < 80 := by exact_mod_cast below.trans_lt cutoffUpper
    have afterInt : 73 < p := by exact_mod_cast after
    interval_cases p <;> first | rfl | exact False.elim ((by decide : ¬Nat.Prime _) prime)
  have volumeJump : switchedPrimeVolume 1 cutoff = volume * factor := by
    rw [switchedPrimeVolume_one_jump (N := 1) (jump := 79) (by norm_num : (0 : ℝ) ≤ 73)
      (by linarith) (by decide) (by decide) (by norm_num) onlyJump]
    unfold volume factor cutoff
    by_cases crosses : log (79 : ℝ) ≤ (3 / 32) * length
    · have atCutoff := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 79)).mp crosses
      have atCutoff' : (((79 : ℕ) : ℝ)) ≤ exp ((3 / 32) * length) := by exact_mod_cast atCutoff
      rw [if_pos ⟨atCutoff', by decide⟩, if_pos crosses]
      norm_num
    · have afterCutoff : ¬(((79 : ℕ) : ℝ) ≤ exp ((3 / 32) * length)) := by
        intro member
        apply crosses
        exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 79)).mpr (by exact_mod_cast member)
      rw [if_neg (fun yes => afterCutoff yes.1), if_neg crosses]
  change (5 / 16 : ℝ) * switchedAllActiveTailVolume N = volume * factor
  rw [← volumeJump, switchedRadialFullVolume_head_tail (by linarith : (7 : ℝ) ≤ cutoff), switchedRadialFullHeadValue]
  rfl

theorem switchedRadialTailVolume_lower {N : ℕ}
    (lower : 46.43 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 46.67) :
    (0.52698352 : ℝ) ≤ switchedAllActiveTailVolume N := by
  let factor := if log (79 : ℝ) ≤ (3 / 32) * log (N : ℝ) then (77 : ℝ) / 78 else 1
  have factorLower : (77 / 78 : ℝ) ≤ factor := by unfold factor; split_ifs <;> norm_num
  have productLower : (0.16682108459 : ℝ) * (77 / 78) ≤ switchedPrimeVolume 1 73 * factor :=
    mul_le_mul switchedRadial_full_volume73_lower factorLower (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 0.16682108459).trans switchedRadial_full_volume73_lower)
  have identity : (5 / 16 : ℝ) * switchedAllActiveTailVolume N = switchedPrimeVolume 1 73 * factor :=
    switchedRadialAllActiveTailVolume_eq lower upper
  rw [← identity] at productLower
  linarith only [productLower]

#print axioms switchedRadialTailVolume_lower

theorem switchedRadialPrincipal_le_physicalScale {N : ℕ} {selberg : ℝ}
    (lower : 46.43 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 46.67)
    (selbergLower : 2.14905 ≤ selberg) (certificate : switchedRadialBeforeCutoff ≤ 0.24175) :
    (((N : ℝ) / 6) * ordinaryHeadVolume N) *
      (switchedRadialPrincipal (log (N : ℝ)) / selberg) ≤
      0.210727 * (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N) := by
  let length := log (N : ℝ)
  let volume := switchedPrimeVolume 1 73
  let factor := if log (79 : ℝ) ≤ (3 / 32) * length then (77 : ℝ) / 78 else 1
  have identity : volume * factor = (5 / 16 : ℝ) * switchedAllActiveTailVolume N :=
    (switchedRadialAllActiveTailVolume_eq lower upper).symm
  have volumeLower : 0.16682108459 ≤ volume := switchedRadial_full_volume73_lower
  have volumePositive : 0 < volume := by linarith only [volumeLower]
  have selbergPositive : 0 < selberg := by linarith only [selbergLower]
  have factorPositive : 0 < factor := by unfold factor; split_ifs <;> norm_num
  have main : switchedRadialPrincipal length / (volume * factor) ≤ switchedRadialBeforeCutoff / volume :=
    switchedRadialPrincipal_le_before_after_switch lower upper volumePositive certificate
  have before := switchedRadial_normalized_price switchedRadialBeforeCutoff_nonnegative
    certificate volumeLower selbergLower
  have common : (5 / 16 : ℝ) * (switchedRadialPrincipal length / (volume * factor)) / selberg ≤ 0.210727 := by
    calc
      _ ≤ (5 / 16 : ℝ) * (switchedRadialBeforeCutoff / volume) / selberg :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left main (by norm_num)) selbergPositive.le
      _ = (5 / 16 : ℝ) * switchedRadialBeforeCutoff / (selberg * volume) := by ring
      _ ≤ _ := before
  have convertBound : (5 / 16 : ℝ) * switchedRadialPrincipal length / selberg ≤ 0.210727 * (volume * factor) := by
    apply (div_le_iff₀ (mul_pos volumePositive factorPositive)).mp
    convert common using 1 <;> ring
  have physical : switchedRadialPrincipal length / selberg ≤ 0.210727 * switchedAllActiveTailVolume N := by
    rw [identity] at convertBound
    have scaled := mul_le_mul_of_nonneg_left convertBound (by norm_num : (0 : ℝ) ≤ 16 / 5)
    convert scaled using 1 <;> ring
  have headNonnegative : 0 ≤ ordinaryHeadVolume N := by
    exact (by norm_num [switchedRadialFullHeadValue] : 0 ≤ ordinaryHeadVolume 1).trans (switchedRadialHead_mono N)
  calc
    _ ≤ ((N : ℝ) / 6 * ordinaryHeadVolume N) * (0.210727 * switchedAllActiveTailVolume N) :=
      mul_le_mul_of_nonneg_left physical (mul_nonneg (by positivity) headNonnegative)
    _ = _ := by ring

#print axioms switchedRadialPrincipal_le_physicalScale

end
end UnifiedSievePilot
