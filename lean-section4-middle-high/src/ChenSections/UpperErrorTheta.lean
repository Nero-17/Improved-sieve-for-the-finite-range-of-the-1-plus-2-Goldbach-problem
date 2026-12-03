import ChenSections.UpperSupportProofSlopes
import Mathlib.NumberTheory.Chebyshev

namespace ChenSections.UpperErrorTheta

open Real Finset UpperSupportProof

theorem psi_closed (x : ℝ) : Chebyshev.psi x = psiLeft ((⌊x⌋₊:ℝ)+1) := by
  rw [Chebyshev.psi_eq_sum_Icc]
  unfold psiLeft
  have he : (⌊x⌋₊:ℝ)+1 = ((⌊x⌋₊+1:ℕ):ℝ) := by push_cast; rfl
  rw [he,Nat.ceil_natCast,Nat.range_succ_eq_Icc_zero]

theorem log_vs_quarter {x : ℝ} (hx : 0 < x) (hlog : 120 ≤ log x) :
    1000*log x ≤ x^(1/4:ℝ) := by
  have h1 : 8000 ≤ exp (log x/8) := by
    calc
      (8000:ℝ) ≤ 2^13 := by norm_num
      _ ≤ (exp 1)^13 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 13 := by rw [←exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have h2 : log x/8 ≤ exp (log x/8) := by linarith [add_one_le_exp (log x/8)]
  have h := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
  rw [rpow_def_of_pos hx,show log x*(1/4) = log x/8+log x/8 by ring,exp_add]
  linarith only [h]

theorem theta_from_integratedPsi (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x)
    (hlog : 120 ≤ log x) : |Chebyshev.theta x-x| ≤ x/(100*log x) := by
  have hxlarge : 100 ≤ x := by linarith [log_le_sub_one_of_pos hx]
  have hx1 : 1 ≤ x := by linarith
  have hfloor := Nat.floor_le hx.le
  have hceil := Nat.lt_floor_add_one x
  obtain ⟨c,hc⟩ := hpsi
  have hs := left_slope_bounds c hc ((⌊x⌋₊:ℝ)+1) (by linarith)
  unfold slopeError at hs
  rw [←psi_closed] at hs
  have hp := Chebyshev.theta_le_psi x
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have hpi : 0 ≤ log (2*Real.pi) := log_nonneg (by linarith [pi_gt_three])
  have hpi' : log (2*Real.pi) ≤ 8 := by linarith [log_le_sub_one_of_pos (show 0<2*Real.pi by positivity),pi_lt_four]
  have hpow : ((⌊x⌋₊:ℝ)+1)^(3/4:ℝ) ≤ 2*x^(3/4:ℝ) := by
    calc
      _ ≤ (2*x)^(3/4:ℝ) := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2:ℝ)^(3/4:ℝ)*x^(3/4:ℝ) := mul_rpow (by norm_num) hx.le
      _ ≤ _ := by gcongr; exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hquarter := log_vs_quarter hx hlog
  have hsqrt : sqrt x * x^(1/4:ℝ) = x^(3/4:ℝ) := by
    rw [sqrt_eq_rpow,←rpow_add hx]; norm_num
  have hS := mul_le_mul_of_nonneg_left (show log x ≤ x^(1/4:ℝ) by linarith)
    (sqrt_nonneg x)
  rw [hsqrt] at hS
  have hunit : 8 ≤ x^(3/4:ℝ) := by
    have h := rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/4:ℝ) ≤ 3/4)
    linarith
  have hab : |Chebyshev.theta x-x| ≤ 6*x^(3/4:ℝ) := by
    obtain ⟨_,ht⟩ := abs_le.mp hθ
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  apply hab.trans
  apply (le_div_iff₀ (by linarith : 0<100*log x)).mpr
  have hp34 := Real.rpow_nonneg hx.le (3/4:ℝ)
  have h := mul_le_mul_of_nonneg_right hquarter hp34
  have hprod : x^(1/4:ℝ)*x^(3/4:ℝ)=x := by rw [←rpow_add hx]; norm_num
  rw [hprod] at h
  nlinarith only [h, mul_nonneg (by linarith : 0≤log x) hp34]

end ChenSections.UpperErrorTheta
