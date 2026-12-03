import ChenSections.DirichletWindowFormulaPoissonCutoff
import ChenSections.DirichletWindowFormulaEuler
import ChenSections.DirichletWindowFormulaLimit
import ChenSections.DirichletLaplaceKernel

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE DirichletLaplaceKernel
open scoped Topology ArithmeticFunction
noncomputable section

theorem poisson_integrable {a : ℝ} (ha : 1/2 ≤ a) : Integrable (poisson a) := by
  apply EF.integrable_exp_neg_abs_half.mono (by unfold poisson; fun_prop)
  filter_upwards with u
  rw [poisson,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.abs_exp,Real.abs_exp,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg u)]

theorem poisson_decay {a : ℝ} (ha : 1/2 ≤ a) (τ t : ℝ) :
    ‖paperFT (modulate τ (poisson a)) t‖ ≤ (2*a*(8+8*τ^2))/(1+t^2) := by
  rw [transform_modulate]
  change ‖paperFT (evenWeight a) _‖ ≤ _
  rw [evenWeight_transform_real (by linarith : 0 < a),Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have ha2 : 1/4 ≤ a^2 := by nlinarith
  have hb : 1+t^2 ≤ (8+8*τ^2)*(a^2+(t-τ)^2) := by
    nlinarith [sq_nonneg (t-2*τ),sq_nonneg (t-τ),mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg τ),
      mul_nonneg (sq_nonneg τ) (sq_nonneg (t-τ))]
  nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2*a)]

theorem poisson_prime_tendsto (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {a : ℝ} (ha : 1/2 < a) (τ : ℝ) :
    Tendsto (fun j : ℕ => ∑' n : ℕ, primeTerm c (modulate τ (poissonCutoff a j)) n)
      atTop (𝓝 (∑' n : ℕ, primeTerm c (modulate τ (poisson a)) n)) := by
  have ha0 : 0 < a := by linarith
  apply tendsto_tsum_of_dominated_convergence ((mangoldt_weight_summable ha).mul_right 8)
  · intro n
    have ht (u : ℝ) : Tendsto (fun j : ℕ => modulate τ (poissonCutoff a j) u) atTop (𝓝 (modulate τ (poisson a) u)) :=
      (poissonCutoff_tendsto ha0 u).mul_const _
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (ht _)).add (tendsto_const_nhds.mul (ht _)))
  · apply Eventually.of_forall
    intro j n
    have hs (z : ℂ) (hz : ‖z‖ ≤ 1) (u : ℝ) :
        ‖z * modulate τ (poissonCutoff a j) u‖ ≤ 4*Real.exp (-a*|u|) := by
      rw [norm_mul,norm_modulate]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (poissonCutoff_bound ha0.le (by positivity) u)
    have h1 := hs _ (hc n) (Real.log n)
    have h2 := hs (starRingEnd ℂ (c n)) (by rw [RCLike.norm_conj]; exact hc n) (-Real.log n)
    rw [abs_neg] at h2
    have hm : 0 ≤ Λ n / Real.sqrt n :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    rw [primeTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hm).trans_eq ?_
    rw [abs_of_nonneg (Real.log_natCast_nonneg n),neg_mul,mul_neg]
    ring

theorem poisson_formula [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) (τ : ℝ) :
    let Z := LZeros (LSeam_of hq hprim)
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT (modulate τ (poisson a)) (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (modulate τ (poisson a)) (gammaOf ρ) =
      literatureRHSchi (parity χ) q (coeff χ) (modulate τ (poisson a)) := by
  have ha0 : 0 < a := by linarith
  have hi := poisson_integrable ha.le
  let C := 2*a*(8+8*τ^2)
  have hC : 0 ≤ C := by unfold C; positivity
  refine formula_of_limit χ hq hprim (K := fun n : ℕ => modulate τ (poissonCutoff a n))
    (fun n => (poissonCutoff_continuous a n).mul (by fun_prop)) (fun n =>
      (poissonCutoff_compact a n (by positivity)).mul_right) (C:=4*C)
    (fun t => (poisson_decay ha.le τ t).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))) ?_ ?_
    (poisson_prime_tendsto _ (fun n => DirichletCharacter.norm_le_one χ _) ha τ)
  · intro n t
    rw [transform_modulate,poissonCutoff_transform hi,norm_mul,norm_mul]
    have hb := poisson_decay ha.le τ t
    rw [transform_modulate] at hb
    calc
      _ ≤ (2*2)*(C/(1+t^2)) := mul_le_mul
        (mul_le_mul (shiftFactor_le ha0.le (by positivity) _) (shiftFactor_le ha0.le (by positivity) _)
          (norm_nonneg _) (by norm_num)) hb (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · intro t
    simp_rw [transform_modulate,poissonCutoff_transform hi]
    simpa only [one_mul] using ((shiftFactor_tendsto ha0 (-(t-τ))).mul
      (shiftFactor_tendsto ha0 (t-τ))).mul_const (paperFT (poisson a) (t-τ:ℝ))

end
end ChenSections.DirichletWindowFormula
