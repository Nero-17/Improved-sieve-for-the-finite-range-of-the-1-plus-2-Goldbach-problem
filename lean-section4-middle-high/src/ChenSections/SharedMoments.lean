import ChenSections.SharedAnalysis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact logarithmic moments of the Chebyshev majorant from section 2. -/

open Set MeasureTheory
open ChenSections.SharedAnalysis

namespace ChenSections.SharedMoments

noncomputable section

private theorem expNeg_range :
    (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hv, hv'⟩
    exact ⟨-Real.log v, neg_pos.mpr (Real.log_neg hv hv'), by simp [Real.exp_log hv]⟩

/-- Substitute v = exp(-t) and evaluate the resulting Gamma integral.
The endpoint v=0 has measure zero, including when k=0. -/
theorem monomialLogMoment (k j : ℕ) :
    (∫ v : ℝ in Ioo 0 1, v^k * (-Real.log v)^j) =
      (j.factorial : ℝ) / ((k : ℝ) + 1)^(j+1) := by
  have hd (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-(Real.exp (-t))) (Ioi 0) t := by
    simpa using (((hasDerivAt_id t).neg).exp).hasDerivWithinAt
  have hi : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    intro a _ b _ h
    exact neg_injective (Real.exp_injective h)
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun v : ℝ => v^k * (-Real.log v)^j)
  rw [expNeg_range] at hchange
  rw [hchange]
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (j : ℝ) + 1) (r := (k : ℝ) + 1) (by positivity) (by positivity)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at hgamma
  simp only [Real.rpow_natCast] at hgamma
  calc
    _ = ∫ t : ℝ in Ioi 0, t^j * Real.exp (-(((k : ℝ)+1)*t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [abs_neg, Real.abs_exp, smul_eq_mul, Real.log_exp, neg_neg,
        ← Real.exp_nat_mul]
      rw [show -(((k : ℝ) + 1) * t) = -t + (k : ℝ) * -t by ring, Real.exp_add]
      ring
    _ = _ := by
      rw [hgamma, show (j : ℝ) + 1 = ((j+1 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, one_pow]
      ring

private theorem monomialLogIntegrable (k j : ℕ) :
    IntegrableOn (fun v : ℝ => v^k * (-Real.log v)^j) (Ioo 0 1) := by
  by_contra hn
  have hzero := integral_undef hn
  rw [monomialLogMoment] at hzero
  have hpos : (0 : ℝ) < (j.factorial : ℝ) / ((k : ℝ) + 1) ^ (j+1) := by positivity
  linarith

private def coefficient : ℕ → ℝ
  | 0 => 2503 | 1 => 5324 | 2 => -1608 | 3 => 87552 | 4 => -342144
  | 5 => 756736 | 6 => -784384 | 7 => 286720 | _ => 0

private def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => x | n+2 => 2*x*cheb x (n+1)-cheb x n

private theorem polynomialExpansion (v : ℝ) :
    momentP v = ∑ k ∈ Finset.range 8, (coefficient k / 10000) * v^k := by
  change (7709 + 5359 * cheb (2*v-1) 1 - 784 * cheb (2*v-1) 2 -
    1363 * cheb (2*v-1) 3 - 431 * cheb (2*v-1) 4 + 67 * cheb (2*v-1) 5 +
    107 * cheb (2*v-1) 6 + 35 * cheb (2*v-1) 7) / 10000 = _
  norm_num [cheb, coefficient, Finset.sum_range_succ]
  ring

theorem polynomialLogMoment (j : ℕ) :
    (∫ v : ℝ in Ioo 0 1, momentP v * (-Real.log v)^j) =
      ∑ k ∈ Finset.range 8, (coefficient k / 10000) *
        ((j.factorial : ℝ) / ((k : ℝ) + 1)^(j+1)) := by
  calc
    _ = ∫ v : ℝ in Ioo 0 1,
        ∑ k ∈ Finset.range 8, (coefficient k/10000)*(v^k*(-Real.log v)^j) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v _
      simp only [polynomialExpansion, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [integral_const_mul, monomialLogMoment]
      · intro k _
        exact (monomialLogIntegrable k j).const_mul _

/-- The three polynomial moments in the order printed in the manuscript. -/
theorem threePolynomialMoments :
    (∫ v : ℝ in Ioo 0 1, momentP v * (-Real.log v)^0) = 839581 / 1050000 ∧
    (∫ v : ℝ in Ioo 0 1, momentP v * (-Real.log v)^1) = 27199673 / 55125000 ∧
    (∫ v : ℝ in Ioo 0 1, momentP v * (-Real.log v)^2) = 8141266457 / 11576250000 := by
  rw [polynomialLogMoment, polynomialLogMoment, polynomialLogMoment]
  norm_num [coefficient, Finset.sum_range_succ, Nat.factorial]


/-- The absolute value of the quadratic Mellin kernel evaluated on Re(s)=1/2. -/
def mellinAbs (t : ℝ) : ℝ :=
  ‖(1 : ℂ) / ((((1 / 2 : ℝ) : ℂ) + t * Complex.I + 1) *
    (((1 / 2 : ℝ) : ℂ) + t * Complex.I + 2))‖

private theorem mellinAbs_eq (t : ℝ) :
    mellinAbs t = 1 / Real.sqrt (denominatorSquared t) := by
  unfold mellinAbs
  rw [norm_div, norm_one]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, denominatorSquared]
  ring


private theorem kernelDensityChange (j : ℕ) (v : ℝ) (h0 : 0 < v) :
    |-(4 / v^2)| • (mellinAbs (4/v-4) * Real.log (4 + (4/v-4))^j) =
        (16 / Real.sqrt (momentQ v)) * (Real.log 4 - Real.log v)^j := by
  have hq : momentQ v = (4 * v ^ 2)^2 * denominatorSquared (4/v-4) := by
    unfold momentQ denominatorSquared
    field_simp [h0.ne']
    ring
  have hroot : Real.sqrt (momentQ v) =
      (4 * v ^ 2) * Real.sqrt (denominatorSquared (4/v-4)) := by
    rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [mellinAbs_eq, hroot, show 4 + (4/v-4) = 4/v by ring,
    Real.log_div (by norm_num) h0.ne', abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  have hden : 0 < denominatorSquared (4/v-4) := by unfold denominatorSquared; positivity
  field_simp [h0.ne', (Real.sqrt_pos.2 hden).ne']
  ring

private theorem kernelChangeOfVariables (j : ℕ) :
    (∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^j) =
      (∫ v : ℝ in Ioo 0 1, (16 / Real.sqrt (momentQ v)) * (Real.log 4 - Real.log v)^j) ∧
    (IntegrableOn (fun t : ℝ => mellinAbs t * Real.log (4+t)^j) (Ioi 0) ↔
      IntegrableOn (fun v : ℝ => (16 / Real.sqrt (momentQ v)) * (Real.log 4 - Real.log v)^j)
        (Ioo 0 1)) := by
  have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun x : ℝ => 4 / x - 4) (-(4 / v^2)) (Ioo 0 1) v := by
    convert (((hasDerivAt_const v (4 : ℝ)).div (hasDerivAt_id v) hv.1.ne').sub_const 4).hasDerivWithinAt using 1 <;> simp
    ring
  have hi : InjOn (fun v : ℝ => 4/v-4) (Ioo 0 1) := by
    intro v hv w hw h
    have he : 4 / v = 4 / w := by linarith
    field_simp [hv.1.ne', hw.1.ne'] at he
    linarith
  have him : (fun v : ℝ => 4/v-4) '' Ioo 0 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      change 0 < 4/v-4
      apply sub_pos.mpr
      exact (lt_div_iff₀ hv.1).2 (by linarith [hv.2])
    · intro ht
      have ht' : 0 < t := ht
      refine ⟨4/(t+4), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
      field_simp
      ring
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi
    (fun t => mellinAbs t * Real.log (4 + t)^j)
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi
    (fun t => mellinAbs t * Real.log (4 + t)^j)
  rw [him] at hchange hint
  refine ⟨hchange.trans (setIntegral_congr_fun measurableSet_Ioo fun v hv =>
    kernelDensityChange j v hv.1), hint.trans ?_⟩
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using kernelDensityChange j v hv.1

private theorem polynomialLogIntegrable (j : ℕ) :
    IntegrableOn (fun v : ℝ => momentP v * (-Real.log v)^j) (Ioo 0 1) := by
  have he : (fun v : ℝ => momentP v * (-Real.log v)^j) =
      fun v => ∑ k ∈ Finset.range 8, (coefficient k / 10000) *
        (v^k * (-Real.log v)^j) := by
    funext v
    simp only [polynomialExpansion, Finset.sum_mul, mul_assoc]
  rw [he]
  exact integrable_finsetSum _ fun k _ => (monomialLogIntegrable k j).const_mul _

private theorem shiftedExpansion (j : ℕ) (v : ℝ) :
    momentP v * (Real.log 4 - Real.log v)^j =
      ∑ k ∈ Finset.range (j+1), ((j.choose k : ℝ) * (Real.log 4)^(j-k)) *
        (momentP v * (-Real.log v)^k) := by
  rw [show Real.log 4 - Real.log v = -Real.log v + Real.log 4 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem shiftedIntegrable (j : ℕ) :
    IntegrableOn (fun v : ℝ => momentP v * (Real.log 4 - Real.log v)^j) (Ioo 0 1) := by
  simp_rw [shiftedExpansion]
  exact integrable_finsetSum _ fun k _ => (polynomialLogIntegrable k).const_mul _

/-- The change of variables and Chebyshev majorant reduce every nonnegative
integer moment of the actual critical-line kernel to finite polynomial moments. -/
theorem mellinLogMoment_le (j : ℕ) :
    (∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^j) ≤
      ∑ k ∈ Finset.range (j+1), ((j.choose k : ℝ) * (Real.log 4)^(j-k)) *
        (∫ v : ℝ in Ioo 0 1, momentP v * (-Real.log v)^k) := by
  rw [(kernelChangeOfVariables j).1]
  calc
    _ ≤ ∫ v : ℝ in Ioo 0 1, momentP v * (Real.log 4 - Real.log v)^j := by
      apply integral_mono_of_nonneg _ (shiftedIntegrable j) _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hv' := Real.log_neg hv.1 hv.2
        have hlog : 0 ≤ Real.log 4 - Real.log v := by
          linarith [Real.log_pos (by norm_num : (1:ℝ)<4)]
        positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have hv' := Real.log_neg hv.1 hv.2
        apply mul_le_mul_of_nonneg_right (quadraticMomentMajorant hv.1.le hv.2.le).le
        exact pow_nonneg (by linarith [Real.log_pos (by norm_num : (1:ℝ)<4)]) _
    _ = _ := by
      simp_rw [shiftedExpansion]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro k _
        rw [integral_const_mul]
      · intro k _
        exact (polynomialLogIntegrable k).const_mul _



/-- Absolute integrability of the original kernel moments on the half-line. -/
theorem mellinLogIntegrable (j : ℕ) :
    IntegrableOn (fun t : ℝ => mellinAbs t * Real.log (4+t)^j) (Ioi 0) := by
  apply (kernelChangeOfVariables j).2.mpr
  apply (shiftedIntegrable j).mono'
  · unfold momentQ
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hlog : 0 ≤ Real.log 4 - Real.log v := by
      linarith [Real.log_pos (by norm_num : (1:ℝ)<4), Real.log_neg hv.1 hv.2]
    have hn : 0 ≤ (16 / Real.sqrt (momentQ v)) * (Real.log 4 - Real.log v)^j := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (quadraticMomentMajorant hv.1.le hv.2.le).le (pow_nonneg hlog j)

private theorem logFour_le : Real.log 4 ≤ 13862944 / 10000000 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13862944/10000000) 16)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- All three half-line bounds for the complex Mellin kernel, with their
strict manuscript margins. -/
theorem threeMellinMoments :
    (∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^0) < 79961 / 100000 ∧
    (∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^1) < 160191 / 100000 ∧
    (∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^2) < 360801 / 100000 := by
  let M (k : ℕ) := ∫ v : ℝ in Ioo 0 1, momentP v * (-Real.log v)^k
  have hm : M 0 = 839581 / 1050000 ∧ M 1 = 27199673 / 55125000 ∧
      M 2 = 8141266457 / 11576250000 := threePolynomialMoments
  have bound (j : ℕ) : (∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^j) ≤
      ∑ k ∈ Finset.range (j+1), ((j.choose k : ℝ) * (Real.log 4)^(j-k)) * M k :=
    mellinLogMoment_le j
  have hsquare := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)) logFour_le 2
  refine ⟨(bound 0).trans_lt ?_, (bound 1).trans_lt ?_, (bound 2).trans_lt ?_⟩
  all_goals norm_num [Finset.sum_range_succ, Nat.choose, hm.1, hm.2.1, hm.2.2]
  all_goals linarith only [logFour_le, hsquare]



private theorem symmetricMellinMoment (j : ℕ) :
    (∫ t : ℝ, mellinAbs t * Real.log (4 + |t|)^j) =
      2 * ∫ t : ℝ in Ioi 0, mellinAbs t * Real.log (4+t)^j := by
  have heven (t : ℝ) : mellinAbs |t| = mellinAbs t := by
    rw [mellinAbs_eq, mellinAbs_eq]
    simp [denominatorSquared, sq_abs]
  calc
    _ = ∫ t : ℝ, mellinAbs |t| * Real.log (4 + |t|)^j := by simp only [heven]
    _ = _ := integral_comp_abs (f := fun t : ℝ => mellinAbs t * Real.log (4+t)^j)

/-- Full real-line moments with the Fourier normalization dτ/(2π). -/
theorem normalizedMellinMoments :
    (∫ t : ℝ, mellinAbs t * Real.log (4 + |t|)^0) / (2 * Real.pi) < 255/1000 ∧
    (∫ t : ℝ, mellinAbs t * Real.log (4 + |t|)^1) / (2 * Real.pi) < 511/1000 ∧
    (∫ t : ℝ, mellinAbs t * Real.log (4 + |t|)^2) / (2 * Real.pi) < 115/100 := by
  obtain ⟨h₀, h₁, h₂⟩ := threeMellinMoments
  have hπ := Real.pi_gt_d2
  constructor
  · rw [symmetricMellinMoment, div_lt_iff₀ (by positivity)]
    linarith only [hπ, h₀]
  constructor
  · rw [symmetricMellinMoment, div_lt_iff₀ (by positivity)]
    linarith only [hπ, h₁]
  · rw [symmetricMellinMoment, div_lt_iff₀ (by positivity)]
    linarith only [hπ, h₂]

end
end ChenSections.SharedMoments

