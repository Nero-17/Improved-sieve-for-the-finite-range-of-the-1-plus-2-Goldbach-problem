import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

namespace ChenSections.LowerRowProof

open scoped ArithmeticFunction
open Function
noncomputable section

/-- A bound which is uniform in the exponent of each prime power in the Euler series. -/
theorem quadratic_mangoldt_decay {n : ℕ} (hn : 0 < n) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2.43 : ℝ) ≤ 3 / (n : ℝ)^2 := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (0.43 : ℝ) := Real.rpow_pos_of_pos hpos _
  have hlog := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hpos] at hlog
  have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
  rw [show (2.43 : ℝ) = 2 + 0.43 by norm_num, Real.rpow_add hpos]
  rw [Real.rpow_two]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hpos) hp) (sq_pos_of_pos hpos)).2
  calc
    _ ≤ (3 * (n : ℝ)^(0.43 : ℝ)) * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

private theorem progression_injective {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Injective (fun k : ℕ => q*k+a) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)

private def progressionBound (B : ℝ) (q a : ℕ) : ℕ → ℝ :=
  extend (fun k : ℕ => q*k+a) (fun k : ℕ => (B*3/(q : ℝ)^2) * (1/(k : ℝ)^2)) 0

private theorem progression_nonneg {B : ℝ} (hB : 0 ≤ B) (q a n : ℕ) :
    0 ≤ progressionBound B q a n := by
  unfold progressionBound extend
  split
  · positivity
  · rfl

private theorem progression_hasSum {q : ℕ} (hq : 0 < q) (B : ℝ) (a : ℕ) :
    HasSum (progressionBound B q a) (B*3/(q : ℝ)^2 * (Real.pi^2/6)) := by
  apply (hasSum_extend_zero (progression_injective hq a)).2
  exact hasSum_zeta_two.mul_left _

private theorem progression_dominate {q a k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {B : ℝ} (hB : 0 ≤ B) :
    B*(3/((q*k+a : ℕ) : ℝ)^2) ≤ progressionBound B q a (q*k+a) := by
  unfold progressionBound
  rw [(progression_injective hq a).extend_apply]
  push_cast
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ B * (3 / ((q : ℝ)*k)^2) := by
      gcongr
      exact le_add_of_nonneg_right (Nat.cast_nonneg a)
    _ = _ := by field_simp

/-- Any absolutely convergent Euler family supported above 1 on the residues
0 and 1 modulo q satisfies the required ordinary-column budget. -/
theorem sparse_euler_tsum_bound {q : ℕ} (hq : 59 ≤ q) {B : ℝ} (hB : 0 ≤ B)
    {f : ℕ → ℂ} (hsmall : ∀ n, n < 2 → f n = 0)
    (hsupport : ∀ n, 2 ≤ n → ¬q ∣ n → ¬q ∣ n-1 → f n = 0)
    (hsize : ∀ n, 2 ≤ n → ‖f n‖ ≤ B*(3/(n : ℝ)^2)) :
    ‖∑' n, f n‖ ≤ B * 0.0046 := by
  have hq' : 0 < q := by omega
  have hsum := (progression_hasSum hq' B 0).add (progression_hasSum hq' B 1)
  have hdom n : ‖f n‖ ≤ progressionBound B q 0 n + progressionBound B q 1 n := by
    rcases lt_or_ge n 2 with hn|hn
    · simpa [hsmall n hn] using add_nonneg
        (progression_nonneg hB q 0 n) (progression_nonneg hB q 1 n)
    by_cases hzero : q ∣ n
    · obtain ⟨k, rfl⟩ := hzero
      have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hn
      have hbound : B*(3/((q*k : ℕ) : ℝ)^2) ≤ progressionBound B q 0 (q*k) := by
        simpa only [Nat.add_zero] using progression_dominate (a := 0) hq' hk hB
      exact (hsize _ hn).trans (hbound.trans
        (le_add_of_nonneg_right (progression_nonneg hB q 1 _)))
    by_cases hone : q ∣ n-1
    · obtain ⟨k, hk⟩ := hone
      have heq : n = q*k+1 := by omega
      have hkpos : 0 < k := by by_contra! h; simp [show k = 0 by omega] at heq; omega
      rw [heq] at hn ⊢
      exact (hsize _ hn).trans ((progression_dominate hq' hkpos hB).trans
        (le_add_of_nonneg_left (progression_nonneg hB q 0 _)))
    simpa [hsupport n hn hzero hone] using add_nonneg
      (progression_nonneg hB q 0 n) (progression_nonneg hB q 1 n)
  have hf := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hdom hsum.summable
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hdom hsum.summable).trans ?_)
  rw [hsum.tsum_eq]
  have hqr : (59 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcoef : 3 / (q : ℝ)^2 * (Real.pi^2/6) ≤ 0.0023 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((q : ℝ)-59)]
  calc
    _ = B*(3/(q : ℝ)^2*(Real.pi^2/6) + 3/(q : ℝ)^2*(Real.pi^2/6)) := by ring
    _ ≤ B * 0.0046 := mul_le_mul_of_nonneg_left (by linarith) hB

end
end ChenSections.LowerRowProof
