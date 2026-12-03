import ChenSections.LowerOrdinaryProof

/-! The ordinary endpoint charges expressed directly in the normalization
of the lower proposition. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic Manuscript
open scoped BigOperators Classical
noncomputable section

theorem lowerProduct_eq (N : ℕ) : lowerProduct N =
    ∏ p ∈ LowerOrdinary.firstCellSievePrimes N, (1-1/((p : ℝ)-1)) := by
  unfold lowerProduct
  apply Finset.prod_congr _ (by intros; rfl)
  ext p
  rw [LowerOrdinary.mem_firstCellSievePrimes]
  simp only [Finset.mem_filter, Finset.mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

theorem lowerProduct_first_cell_bound (N : ℕ) : (0.1803 : ℝ) < lowerProduct N := by
  rw [lowerProduct_eq]
  exact LowerOrdinary.first_cell_survival_lower_bound N

private theorem normalized_reciprocals {N : ℕ} (hN : 0 < N) :
    (1 : ℝ)/Real.sqrt N = Real.exp (-Real.log N / 2) ∧
      (1 : ℝ)/N = Real.exp (-Real.log N) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor
  · rw [neg_div, Real.exp_neg, ← one_div]
    congr 1
    rw [Real.exp_half, Real.exp_log hp]
  · rw [Real.exp_neg, Real.exp_log hp, one_div]

/-- The total sampling endpoints, proper prime powers, the unit complement
and the restored chains are below the 4×10⁻⁷ charge at every N in the cell. -/
theorem aggregate_small_costs {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43) :
    (Real.sqrt N * Real.log N / 2 + Real.log N / 4 + 16 * Real.log N * mediumCutoff) /
      (((N : ℝ)/6) * lowerProduct N) < 0.0000004 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.mpr hn
  have hv := lowerProduct_pos N
  have hexp₁ : 1 / Real.sqrt (N : ℝ) ≤ Real.exp ((-42.83 : ℝ)/2) := by
    rw [(normalized_reciprocals hN).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp₂ : 1 / (N : ℝ) ≤ Real.exp (-42.83) := by
    rw [(normalized_reciprocals hN).2]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₁ := mul_le_mul hexp₁ (show Real.log (N : ℝ)/2 ≤ 43/2 by linarith)
    (by linarith : 0 ≤ Real.log (N : ℝ)/2) (Real.exp_pos _).le
  have hmedium : 0 ≤ mediumCutoff := (Real.exp_pos _).le
  have hbrace : Real.log (N : ℝ)/4 + 16*Real.log N*mediumCutoff ≤
      43/4+16*43*mediumCutoff := by
    nlinarith [mul_le_mul_of_nonneg_right hhi hmedium]
  have h₂ := mul_le_mul hexp₂ hbrace
    (by nlinarith [mul_nonneg (show 0 ≤ Real.log (N : ℝ) by linarith) hmedium])
    (Real.exp_pos _).le
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ 6 / lowerProduct N by positivity)
  have hb := LowerOrdinary.remaining_ordinary_costs (lowerProduct N) (lowerProduct_first_cell_bound N).le
  change _ < (0.0000004 : ℝ)
  calc
    _ = 6/lowerProduct N * ((1/Real.sqrt (N : ℝ))*(Real.log N/2) +
        (1/(N : ℝ))*(Real.log N/4+16*Real.log N*mediumCutoff)) := by
      field_simp
      nlinarith only [Real.sq_sqrt hn.le,
        congrArg (fun x : ℝ => x * Real.log N) (Real.sq_sqrt hn.le)]
    _ ≤ _ := h₃
    _ < _ := by
      dsimp [mediumCutoff]
      convert hb using 1
      ring

/-- The extra half of the large-square sampled main terms costs 0.000016
in the same manuscript units, uniformly over the primes dividing N. -/
theorem square_tail_sampling_charge (N : ℕ) :
    43/(4*lowerProduct N*(mediumCutoff-1)) < 0.000016 := by
  have hq := mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 15)
    (Real.add_one_le_exp (3/16)) (by norm_num : (0 : ℝ) ≤ 3/16+1)
    (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add] at hq
  norm_num at hq
  have hy : (3800000 : ℝ) < mediumCutoff := by unfold mediumCutoff; norm_num; linarith
  have hv := lowerProduct_first_cell_bound N
  apply (div_lt_iff₀ (show 0 < 4*lowerProduct N*(mediumCutoff-1) by
    exact mul_pos (by linarith) (by linarith))).2
  nlinarith [mul_le_mul hv.le (show (3799999 : ℝ) ≤ mediumCutoff-1 by linarith)
    (by norm_num : (0 : ℝ) ≤ 3799999) (lowerProduct_pos N).le]

end
end ChenSections.LowerOrdinaryProof
