import Mathlib.Analysis.Complex.ExponentialBounds
import ChenSections.SharedWindowsSieve
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A finite rational certificate for the reciprocal-prime masses of the two
short windows. Each reciprocal is rounded upwards to the nearest 10⁻¹².
The numerical bounds are checked by Lean kernel reduction. -/
namespace ChenSections.SharedWindows

open Finset Real ChenSections.WindowSieve

private noncomputable def primeTerm (n : ℕ) : ℝ := if n.Prime then 1/(n:ℝ) else 0

private theorem reciprocal_rounded (n : ℕ) (hp : n.Prime) :
    10^12 * (1/(n:ℝ)) ≤ (rounded n : ℝ) := by
  have h := Nat.mod_add_div (10^12+n-1) n
  have hmod := Nat.mod_lt (10^12+n-1) hp.pos
  have hn : 10^12 ≤ rounded n * n := by
    unfold rounded
    rw [mul_comm]
    omega
  have hr : (10^12 : ℝ) ≤ (rounded n : ℝ) * n := by exact_mod_cast hn
  rw [mul_one_div]
  exact (div_le_iff₀ (by exact_mod_cast hp.pos)).mpr hr

private theorem reciprocal_interval (a b : ℕ) :
    10^12 * (∑ n ∈ Ico a b, primeTerm n) ≤ (mass a b : ℝ) := by
  rw [mass, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · simpa only [primeTerm, ite_eq_left hp] using reciprocal_rounded n hp
  · simp [primeTerm, hp]

private theorem finite_mass (s : Finset ℕ) {lo hi : ℕ}
    (hs : ∀ n ∈ s, n.Prime ∧ lo ≤ n ∧ n < hi) :
    ∑ n ∈ s, 1/(n:ℝ) ≤ ∑ n ∈ Ico lo hi, primeTerm n := by
  calc
    _ = ∑ n ∈ s, primeTerm n := Finset.sum_congr rfl fun n hn => by simp [primeTerm, (hs n hn).1]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Ico.mpr (hs n hn).2)
      (fun n hn _ => by unfold primeTerm; split_ifs <;> positivity)

theorem first_integer_window {s : Finset ℕ}
    (hs : ∀ n ∈ s, n.Prime ∧ 56 ≤ n ∧ n < 8248) : ∑ n ∈ s, 1/(n:ℝ) ≤ 0.782 := by
  have h := reciprocal_interval 56 8248
  have hb : (mass 56 8248 : ℝ) ≤ 781221189444 := by exact_mod_cast first_budget
  apply (finite_mass s hs).trans
  calc
    _ ≤ 781221189444 / (10^12:ℝ) :=
      (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using h.trans hb)
    _ ≤ 0.782 := by norm_num

theorem second_integer_window {s : Finset ℕ}
    (hs : ∀ n ∈ s, n.Prime ∧ 7936 ≤ n ∧ n < 306944) : ∑ n ∈ s, 1/(n:ℝ) ≤ 0.341 := by
  have h := reciprocal_interval 7936 306944
  have hb : (mass 7936 306944 : ℝ) ≤ 340371628960 := by exact_mod_cast second_budget
  apply (finite_mass s hs).trans
  calc
    _ ≤ 340371628960 / (10^12:ℝ) :=
      (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using h.trans hb)
    _ ≤ 0.341 := by norm_num

/-- Both sharp logarithmic intervals fit inside the integer ranges used
by the kernel-checked prime reciprocal sums. -/
theorem logarithmic_window_endpoints :
    log 56 < 4.0625 ∧ 9 < log 8248 ∧ log 7936 < 9 ∧ 12.625 < log 306944 := by
  have hup (n : ℕ) (x : ℝ) (hx : 0 < x) :
      log ((2:ℝ)^n*x) ≤ n*log 2 + (x-1) := by
    rw [log_mul (by positivity) hx.ne', log_pow]
    exact add_le_add (le_refl _) (log_le_sub_one_of_pos hx)
  have h₁ := hup 6 (7/8) (by norm_num)
  have h₃ := hup 13 (31/32) (by norm_num)
  norm_num at h₁ h₃
  have h₂ : log ((2:ℝ)^13) < log 8248 := log_lt_log (by positivity) (by norm_num)
  rw [log_pow] at h₂
  norm_num at h₂
  let x : ℝ := (306944 - 262144) / (306944 + 262144)
  have hx : 0 ≤ x := by norm_num [x]
  have hx' : x < 1 := by norm_num [x]
  have h₄ := Real.sum_range_le_log_div hx hx' 1
  norm_num [Finset.sum_range_succ] at h₄
  have he : (306944:ℝ) = 2^18 * ((1+x)/(1-x)) := by norm_num [x]
  have hlog : log 306944 = 18*log 2 + log ((1+x)/(1-x)) := by
    rw [he, log_mul (by positivity) (by norm_num [x]), log_pow]; norm_num
  dsimp [x] at h₄ hlog
  norm_num at h₄ hlog
  exact ⟨by linarith [Real.log_two_lt_d9], by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_two_lt_d9], by linarith [Real.log_two_gt_d9]⟩

theorem first_window_support {n : ℕ} (hp : n.Prime)
    (h : 4.0625 ≤ log n ∧ log n ≤ 9) : 56 ≤ n ∧ n < 8248 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp.pos
  have h₁ := (log_lt_log_iff (by norm_num : (0:ℝ) < 56) hn).mp
    (logarithmic_window_endpoints.1.trans_le h.1)
  have h₂ := (log_lt_log_iff hn (by norm_num : (0:ℝ) < 8248)).mp
    (h.2.trans_lt logarithmic_window_endpoints.2.1)
  exact ⟨by exact_mod_cast h₁.le, by exact_mod_cast h₂⟩

theorem second_window_support {n : ℕ} (hp : n.Prime)
    (h : 9 ≤ log n ∧ log n ≤ 12.625) : 7936 ≤ n ∧ n < 306944 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp.pos
  have h₁ := (log_lt_log_iff (by norm_num : (0:ℝ) < 7936) hn).mp
    (logarithmic_window_endpoints.2.2.1.trans_le h.1)
  have h₂ := (log_lt_log_iff hn (by norm_num : (0:ℝ) < 306944)).mp
    (h.2.trans_lt logarithmic_window_endpoints.2.2.2)
  exact ⟨by exact_mod_cast h₁.le, by exact_mod_cast h₂⟩

end ChenSections.SharedWindows
