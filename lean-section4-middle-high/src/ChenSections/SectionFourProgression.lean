import ChenSections.LowerOrdinaryProofNativePoisson
import ChenSections.LowerOrdinaryProofHadamard
import ChenSections.LowerRowProofEulerLower

namespace ChenSections.SectionFourProgression

open LowerOrdinaryProof LowerRowProof DirichletWindowFormula DirichletLaplaceKernel
  DirichletGammaIntegral Complex MeasureTheory Zeta23 Zeta23.ThmE
open scoped Classical
noncomputable section

private theorem quadratic_arch {x : ℝ} (hx : 1 ≤ x) {f : ℕ} (hf : 0 < f)
    {κ : ℕ} (hκ : κ ≤ 1) :
    ‖spectralArch κ f (oneSided (3/2) x)‖ ≤ x^2 + (Real.log f + 18)*x := by
  have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hx0 : 0 < x := by linarith
  have hc : Continuous (leftWeight (3/2) x) := by unfold leftWeight; fun_prop
  change ‖spectralArch κ f (leftWeight (3/2) x)‖ ≤ _
  rw [spectralArch_gamma_conductor hc (leftWeight_integrable (by norm_num) hx0)
    (leftWeight_transform_bound (by norm_num) hx0) f κ hκ]
  apply (norm_add_le ..).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlf := Real.log_nonneg (Nat.one_le_cast.mpr hf)
  have hlπ : |Real.log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_lt_four]
  have hL : |Real.log ((f : ℝ)/Real.pi)| ≤ Real.log f + 3 := by
    rw [Real.log_div (Nat.cast_ne_zero.mpr hf.ne') Real.pi_ne_zero]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlf]; linarith)
  have hb : 1/4 ≤ 1/4+(κ : ℝ)/2 := le_add_of_nonneg_right (by positivity)
  have hg := quadratic_gamma_bound hx hb (by linarith : 1/4+(κ : ℝ)/2<1)
  have hm := mul_le_mul (left_zero_norm hx) hL (abs_nonneg _) hx0.le
  nlinarith only [hg, hm]

private theorem quadratic_minimum_size {N : ℕ} (hlo : 42.83 ≤ Real.log (N : ℝ)) :
    4096 ≤ (N : ℝ) := by
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (show N ≠ 0 by rintro rfl; norm_num at hlo))
  by_contra! h
  have hc := Real.log_lt_log hnpos h
  rw [show (4096 : ℝ) = 2^12 by norm_num, Real.log_pow] at hc
  norm_num at hc
  linarith [Real.log_two_lt_d9]

private theorem quadratic_log_add_le_of_level {N f : ℕ} (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hlevel : Real.log (f : ℝ) ≤ 3/5 * Real.log (N : ℝ)) :
    Real.log (f : ℝ) + 23 ≤ (N : ℝ) := by
  have hsize := quadratic_minimum_size hlo
  have hnpos : 0 < (N : ℝ) := by linarith
  linarith [Real.log_le_sub_one_of_pos hnpos]

/-- The primitive quadratic formula before averaging parity and Euler terms. -/
theorem quadratic_hadamard_of_log_add_le [GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hf : 1 < f) (hp : χ.IsPrimitive)
    (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hlog : Real.log (f : ℝ) + 23 ≤ (N : ℝ)) :
    primitiveHadamardColumnBound N f χ := by
  let Z := LZeros (LSeam_of hf hp)
  let A := spectralArch (parity χ) f (oneSided (3/2) N)
  let S := ∑' ρ : Z.carrier, (Z.mult ρ : ℂ)*((N : ℂ)^((ρ : ℂ)+2)/(((ρ : ℂ)+1)*(ρ+2)))
  let E := (N : ℂ)*(-logDeriv χ⁻¹.LFunction 2) - (-logDeriv χ⁻¹.LFunction 3)
  let B := (Real.log f/2+outerArchimedeanTerm χ+(logDeriv χ.LFunction 2.43).re)/1.93
  have hN := Nat.pos_of_ne_zero (show N ≠ 0 by rintro rfl; norm_num at hlo)
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsize := quadratic_minimum_size hlo
  have hE : ‖E‖ ≤ (N : ℝ)*4+4 := by
    apply (norm_sub_le ..).trans
    rw [norm_mul, Complex.norm_natCast, norm_neg, norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (individual_logDeriv_norm_le_four χ⁻¹ (s := 2) (by norm_num)) hnpos.le)
      (individual_logDeriv_norm_le_four χ⁻¹ (s := 3) (by norm_num))
  have hA : ‖A‖ ≤ (N : ℝ)^2+(Real.log f+18)*N :=
    quadratic_arch (by exact_mod_cast hN) (by omega) (parity_le_one' χ)
  have hS : ‖S‖ ≤ ((N : ℝ)^2*Real.sqrt N)*B := by
    apply quadratic_zero_trace_bound χ hf hp hN
    simpa only [B, outerArchimedeanTerm, parity] using
      DirichletPoissonZeroMass.quadratic_poisson χ hf hp
  have hF : (N : ℂ)^2*fullColumn N f χ = A-S-E :=
    quadratic_dirichlet_formula χ hf hp (ne_one_of_primitive hf hp) hN
  have hnorm := congrArg norm hF
  rw [norm_mul, norm_pow, Complex.norm_natCast] at hnorm
  have htri := (norm_sub_le (A-S) E).trans
    (add_le_add (norm_sub_le A S) (le_rfl : ‖E‖ ≤ ‖E‖))
  have hres := mul_le_mul_of_nonneg_right hlog hnpos.le
  unfold primitiveHadamardColumnBound
  simp only [ite_eq_right hf.ne', sub_zero, add_zero]
  change ‖fullColumn N f χ‖ ≤ Real.sqrt N * B+2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hnpos)
  rw [hnorm]
  nlinarith only [htri,hS,hA,hE,hres,hsize]

theorem quadratic_hadamard [GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hf : 1 < f) (hp : χ.IsPrimitive)
    (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hlevel : Real.log (f : ℝ) ≤ 3/5 * Real.log (N : ℝ)) :
    primitiveHadamardColumnBound N f χ :=
  quadratic_hadamard_of_log_add_le χ hf hp hlo (quadratic_log_add_le_of_level hlo hlevel)

/-- The actual quadratic character sum, with the individual-conductor charge
of (30) and a uniform additive residue of two. -/
theorem quadratic_primitive_of_log_add_le [GeneralizedRiemannHypothesis] {N f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hp : χ.IsPrimitive) (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hlog : Real.log (f : ℝ) + 23 ≤ (N : ℝ)) :
    ‖fullColumn N f χ - (if f = 1 then (N : ℂ)/6 else 0)‖ ≤
      Real.sqrt N * ((50/193)*Real.log f - 1/16 + (if f = 1 then 3/5 else 0)) + 2 := by
  by_cases hf : f = 1
  · subst f
    have hN := Nat.pos_of_ne_zero (show N ≠ 0 by rintro rfl; norm_num at hlo)
    have h := principal_full_quadratic IntegratedZetaPerron.integrated_psi_bound N hN hlo χ
    norm_num at h ⊢
    exact h
  · have hf' : 1 < f := by have := NeZero.pos f; omega
    simpa only [show (0.6 : ℝ) = 3/5 by norm_num] using
      ordinary_lower_column_of_individual χ (quadratic_hadamard_of_log_add_le χ hf' hp hlo hlog)

theorem quadratic_primitive [GeneralizedRiemannHypothesis] {N f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (hp : χ.IsPrimitive) (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hlevel : Real.log (f : ℝ) ≤ 3/5 * Real.log (N : ℝ)) :
    ‖fullColumn N f χ - (if f = 1 then (N : ℂ)/6 else 0)‖ ≤
      Real.sqrt N * ((50/193)*Real.log f - 1/16 + (if f = 1 then 3/5 else 0)) + 2 :=
  quadratic_primitive_of_log_add_le χ hp hlo (quadratic_log_add_le_of_level hlo hlevel)

/-- The unpruned principal triangular column at level one. -/
theorem linear_principal [GeneralizedRiemannHypothesis] {N : ℕ}
    (hlo : 42.83 ≤ Real.log (N : ℝ)) :
    |(∑ n ∈ Finset.range N, (1-(n : ℝ)/N)*ArithmeticFunction.vonMangoldt n) -
      (N : ℝ)/2| ≤ (1/10 : ℝ)*Real.sqrt N := by
  have hN := Nat.pos_of_ne_zero (show N ≠ 0 by rintro rfl; norm_num at hlo)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h := ramp_deviation_first_cell IntegratedZetaPerron.integrated_psi_bound
    hN hlo N le_rfl
  have hcol : (∑ n ∈ Finset.range N,
      (1-(n : ℝ)/N)*ArithmeticFunction.vonMangoldt n) -
      (N : ℝ)/2 = rampDeviation N / N := by
    unfold rampDeviation
    rw [integrated_at_nat, sub_div, Finset.sum_div]
    have hs (n : ℕ) : (1-(n : ℝ)/N)*ArithmeticFunction.vonMangoldt n =
        (((N : ℝ)-n)*ArithmeticFunction.vonMangoldt n)/N := by field_simp [hn.ne'] <;> ring
    simp_rw [hs]
    field_simp [hn.ne'] <;> ring
  rw [hcol, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  linarith only [h]

end
end ChenSections.SectionFourProgression
