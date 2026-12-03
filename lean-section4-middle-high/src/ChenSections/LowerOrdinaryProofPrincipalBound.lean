import ChenSections.LowerOrdinaryProofPrincipal
import ChenSections.LowerOrdinaryProofAnalyticReduction

/-! The level-one lower-sieve character estimate from the project’s
integrated zeta bound, with its unknown integration constant eliminated
by evaluation at the fixed integer 18. -/

namespace ChenSections.LowerOrdinaryProof
open UpperSupportProof PrimitiveCharacters
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

theorem integrated_integer_trivial (k : ℕ) : 0 ≤ integratedPsi (k : ℝ) ∧ integratedPsi (k : ℝ) ≤ (k : ℝ)^3 := by
  rw [integrated_at_nat]
  have hlt (n : ℕ) (h : n ∈ Finset.range k) : (n : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp h).le
  refine ⟨Finset.sum_nonneg (fun n h => mul_nonneg (sub_nonneg.mpr (hlt n h)) ArithmeticFunction.vonMangoldt_nonneg),?_⟩
  have hh (n : ℕ) (h : n ∈ Finset.range k) : ((k : ℝ)-n)*Λ n ≤ (k : ℝ)*k := by
    have hl : Real.log (n : ℝ) ≤ n := by
      by_cases he : n=0
      · simp [he]
      · linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by exact_mod_cast Nat.pos_of_ne_zero he)]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (ArithmeticFunction.vonMangoldt_le_log.trans (hl.trans (hlt n h))) ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  exact (Finset.sum_le_sum hh).trans_eq (by simp; ring)

private theorem arch_log_range : 0 ≤ Real.log (2*Real.pi) ∧ Real.log (2*Real.pi) ≤ 7 := by
  refine ⟨Real.log_nonneg (by linarith [Real.pi_gt_three]),?_⟩
  linarith [Real.log_le_sub_one_of_pos (show 0 < 2*Real.pi by positivity), Real.pi_lt_four]

theorem integrated_constant_at_18 (c : ℝ)
    (hc : ∀ x : ℝ, 18 ≤ x → |integratedError c x| ≤ 0.047*x^(3/2 : ℝ)) : |c| ≤ 10000 := by
  have h := abs_le.mp (hc 18 le_rfl)
  unfold integratedError at h
  have hz := integrated_integer_trivial 18
  norm_num at hz
  have he : (18 : ℝ)^(3/2 : ℝ) ≤ 324 := by
    calc
      _ ≤ (18 : ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  exact abs_le.mpr ⟨by linarith [h.1,h.2,hz.1,hz.2,arch_log_range.1,arch_log_range.2],
    by linarith [h.1,h.2,hz.1,hz.2,arch_log_range.1,arch_log_range.2]⟩

theorem ramp_deviation_first_cell (hpsi : IntegratedPsiBound) {N : ℕ} (hN : 0<N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) :
    ∀ k : ℕ, k ≤ N → |rampDeviation k| ≤ (1/10 : ℝ)*(N : ℝ)*Real.sqrt N := by
  obtain ⟨c,hc⟩ := hpsi
  have hC := abs_le.mp (integrated_constant_at_18 c hc)
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsize : (65536 : ℝ) ≤ N := by
    by_contra! h
    have hc' := Real.log_lt_log hn h
    rw [show (65536:ℝ)=2^16 by norm_num,Real.log_pow] at hc'
    norm_num at hc'
    linarith [Real.log_two_lt_d9]
  have hs : 256 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hsize)
  have hprod := mul_le_mul hsize hs (by norm_num : 0 ≤ (256:ℝ)) hn.le
  have hlin := mul_le_mul_of_nonneg_left hs hn.le
  intro k hk
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  by_cases hsmall : k<18
  · have hk18 : (k : ℝ) ≤ 18 := by exact_mod_cast hsmall.le
    have htriv := integrated_integer_trivial k
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk18 2
    have hcube := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk18 3
    unfold rampDeviation
    exact abs_le.mpr ⟨by nlinarith [htriv.1],by nlinarith [htriv.2,sq_nonneg (k : ℝ)]⟩
  · have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0<k by omega)
    have hr := abs_le.mp (hc k (by exact_mod_cast (le_of_not_gt hsmall)))
    unfold integratedError at hr
    have hshape : (k : ℝ)^(3/2 : ℝ) = (k : ℝ)*Real.sqrt k := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hkpos,Real.rpow_one,← Real.sqrt_eq_rpow]
    have hpow : (k : ℝ)*Real.sqrt k ≤ (N : ℝ)*Real.sqrt N :=
      mul_le_mul hkN (Real.sqrt_le_sqrt hkN) (Real.sqrt_nonneg _) hn.le
    rw [hshape] at hr
    have hl := mul_le_mul hkN arch_log_range.2 arch_log_range.1 hn.le
    have hz := mul_nonneg hkpos.le arch_log_range.1
    unfold rampDeviation
    exact abs_le.mpr ⟨by linarith only [hr.1,hC.1,hpow,hprod,hlin,hl],
      by linarith only [hr.2,hC.2,hpow,hprod,hlin,hz]⟩

theorem principal_full_quadratic (hpsi : IntegratedPsiBound) (N : ℕ)
    (hN : 0<N) (hlo : 42.83 ≤ Real.log (N : ℝ)) (χ : DirichletCharacter ℂ 1) :
    ‖fullColumn N 1 χ - (N : ℂ)/6‖ ≤ Real.sqrt N * (-1/16+0.6) + 2 := by
  have h := principal_quadratic_from_ramp hN (ramp_deviation_first_cell hpsi hN hlo)
  have hz : fullColumn N 1 χ - (N : ℂ)/6 =
      (((∑ n ∈ Finset.range N, mangoldtWeight N n) - (N : ℝ)/6 : ℝ) : ℂ) := by
    rw [full_column_level_one]
    push_cast
    rfl
  rw [hz,Complex.norm_real,Real.norm_eq_abs]
  linarith [Real.sqrt_nonneg (N : ℝ)]

end
end ChenSections.LowerOrdinaryProof
