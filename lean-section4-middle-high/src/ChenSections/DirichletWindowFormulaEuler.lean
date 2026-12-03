import ChenSections.DirichletWindowFormulaCutoff
import ChenSections.DirichletWindowFormulaPrime
import Mathlib.Analysis.Normed.Group.Tannery

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology ArithmeticFunction
noncomputable section

theorem mangoldt_weight_summable {a : ℝ} (ha : 1/2 < a) :
    Summable (fun n : ℕ => Λ n / Real.sqrt n * Real.exp (a*(-Real.log n))) := by
  have hs : LSeriesSummable (fun n => (Λ n : ℂ)) ((a+1/2:ℝ):ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; linarith)
  apply (summable_norm_iff.mpr hs).congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Real.rpow_add hp,← Real.sqrt_eq_rpow]
  rw [show a*(-Real.log n) = -(Real.log n*a) by ring, Real.exp_neg,← Real.rpow_def_of_pos hp]
  ring

theorem cutoff_prime_tendsto (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {a x : ℝ}
    (ha : 1/2 < a) (hx : 0 < x) :
    Tendsto (fun j : ℕ => ∑' n : ℕ, primeTerm c (cutoff a x j) n)
      atTop (𝓝 (∑' n : ℕ, primeTerm c (oneSided a x) n)) := by
  classical
  let A := fun n : ℕ => if n ≤ ⌈x⌉₊ then (4*x) * Real.exp (a*Real.log n) else 0
  have hpos : Summable (fun n : ℕ => Λ n / Real.sqrt n * A n) := by
    apply summable_of_hasFiniteSupport ((Set.finite_Iic ⌈x⌉₊).subset ?_)
    intro n hn
    by_contra hh
    exact hn (by simp [A,show ¬ n ≤ ⌈x⌉₊ from hh])
  have hneg := (mangoldt_weight_summable ha).mul_right (4*x)
  apply tendsto_tsum_of_dominated_convergence (hpos.add hneg)
  · intro n
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [cutoff_value_eventually a x (Real.log n) hx,
      cutoff_value_eventually a x (-Real.log n) hx] with j h1 h2
    simp [primeTerm,h1,h2]
  · apply Eventually.of_forall
    intro j n
    have hpos' : ‖cutoff a x j (Real.log n)‖ ≤ A n := by
      by_cases hnx : n ≤ ⌈x⌉₊
      · simpa [A,hnx] using cutoff_norm a x j (Real.log n) hx.le (by positivity)
      · have hx' : x < (n:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast lt_of_not_ge hnx)
        have hlog := Real.log_le_log hx hx'.le
        simp [A,hnx,cutoff_right a x j _ hx (by positivity) hlog]
    have hneg' := cutoff_norm a x j (-Real.log n) hx.le (by positivity)
    have h1 : ‖c n * cutoff a x j (Real.log n)‖ ≤ A n := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans hpos'
    have h2 : ‖starRingEnd ℂ (c n) * cutoff a x j (-Real.log n)‖ ≤
        (4*x)*Real.exp (a*(-Real.log n)) := by
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans hneg'
    have hm : 0 ≤ Λ n / Real.sqrt n :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    rw [primeTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hm).trans_eq ?_
    ring

end
end ChenSections.DirichletWindowFormula
