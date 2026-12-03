import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Numerical certificates for the last subsection of `tail-proof.tex`.
The exponential-mixture quadrature and the estimates for the sieve terms
are separate analytic inputs. -/

namespace ChenSections.UpperPositivity

open Finset Real

/-- Range reduction by a power of two, followed by a degree-15 polynomial
for the logarithm and a rigorous bound for its tail. -/
private theorem logBounds {q x lo hi : ℝ} (k : ℕ)
    (hx : 0 ≤ x) (hx' : x < 1)
    (hq : q = 2 ^ k * ((1 + x) / (1 - x)))
    (hlo : lo < k * 0.6931471803 +
      2 * ∑ i ∈ range 8, x ^ (2 * i + 1) / (2 * i + 1))
    (hhi : k * 0.6931471808 + 2 *
      ((∑ i ∈ range 8, x ^ (2 * i + 1) / (2 * i + 1)) +
        x ^ 17 / (1 - x ^ 2)) < hi) :
    lo < log q ∧ log q < hi := by
  have h₁ := Real.sum_range_le_log_div hx hx' 8
  have h₂ := Real.log_div_le_sum_range_add hx hx' 8
  have h₃ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  have h₄ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  rw [hq, Real.log_mul (by positivity) hpos.ne', Real.log_pow]
  norm_num at h₂
  constructor <;> linarith

local macro "bound_log " x:term " scale " k:num : tactic =>
  `(tactic| (apply logBounds (x := $x) $k <;> norm_num [Finset.sum_range_succ]))

/-- The three scalar logarithms in the positivity argument. -/
theorem scalar_logarithms :
    1.47648 < log (0.4786 / 0.089 - 1) ∧
    log ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3)) < 2.30706 ∧
    log ((1/3) / 0.089) < 1.32051 := by
  have h₁ : 1.47648 < log (0.4786 / 0.089 - 1) ∧
      log (0.4786 / 0.089 - 1) < 1.47649 := by
    bound_log (((0.4786 / 0.089 - 1)/4-1)/((0.4786 / 0.089 - 1)/4+1)) scale 2
  have h₂ : 2.30705 < log ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3)) ∧
      log ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3)) < 2.30706 := by
    bound_log (((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3) - 8) /
               ((0.4786 / 0.089 - 1) * (1/3) / (0.4786 - 1/3) + 8)) scale 3
  have h₃ : 1.32050 < log ((1/3) / 0.089) ∧ log ((1/3) / 0.089) < 1.32051 := by
    bound_log (((1/3) / 0.089 - 2)/((1/3) / 0.089 + 2)) scale 1
  exact ⟨h₁.1, h₂.2, h₃.2⟩

/-- The coefficient following (log 2)/u is negative at every index. -/
theorem switched_coefficient_neg (n : ℕ) (hn : 0 < n) :
    log 2 - (∑ j ∈ range n, (3 / 2 : ℝ) ^ (j + 1) / (j + 1)) < 0 := by
  have h := Finset.single_le_sum (f := fun j : ℕ => (3/2 : ℝ) ^ (j + 1) / (j + 1))
    (fun j _ => by positivity) (Finset.mem_range.mpr hn)
  norm_num at h
  linarith [Real.log_two_lt_d9]

/-- The exact finite polynomial after term eight. The first two inputs are
logarithm upper bounds, and all their coefficients are positive. -/
noncomputable def switchedPolynomial (logTwo logRatio : ℝ) : ℝ :=
  logTwo * logRatio + ∑ i ∈ range 8,
    (logTwo - ∑ j ∈ range (i + 1), (3 / 2 : ℝ) ^ (j + 1) / (j + 1)) *
      (((1/3 : ℝ) ^ (i + 1) - (0.089 : ℝ) ^ (i + 1)) / (i + 1))

theorem switched_polynomial_bound :
    switchedPolynomial (log 2) (log ((1/3) / 0.089)) < 0.56071 := by
  have hratio := scalar_logarithms.2.2
  have hlog := Real.log_two_lt_d9
  have hf : log 2 * log ((1/3) / 0.089) ≤ 0.6931471808 * 1.32051 :=
    mul_le_mul hlog.le hratio.le (Real.log_nonneg (by norm_num)) (by norm_num)
  unfold switchedPolynomial
  norm_num [Finset.sum_range_succ] at *
  linarith

/-- Exact normalization of the five sample bounds in the exponential-mixture
quadrature, with H=t/a−4. -/
theorem quadrature_constants :
    (0.0320 : ℝ) < ((0.4786 / 0.089 - 4)^3 / 12) * (0.09115+0.05585) ∧
    ((0.4786 / 0.089 - 4 : ℝ)^3 / 60) * (0.45152 + 8*0.28559 + 0.22867) < 0.1292 := by
  constructor <;> norm_num

/-- Reduced endpoint budgets for the three branches and the switched error,
after substitution of the scalar bounds quoted in the paper. -/
theorem endpoint_budgets :
    (11.2273 : ℝ) < (1-10^(-10 : ℤ)) * 2*1.78107 / 0.4786 * (1.47648 + 0.0320) ∧
    (1+2/4600 : ℝ)*(1+10^(-10 : ℤ))/(2*0.089*(1-10^(-15 : ℤ))) *
      (2*1.78108/(0.4786 / 0.089)*(2.30706+0.1292) +
       4*1.78108*0.089/(0.4786-1/3)/4600^2) < 9.0704 ∧
    (1+10^(-10 : ℤ) : ℝ)*1.78108/0.474 * 1.0001 * (1+4/4600) *
      (0.56071+2/4600^2 + (1.32051+2/4600^2)*(6*0.0001/4600+8/4600^2)) < 2.1090 ∧
    36*1.0001/(0.74*(0.0001/1.0001)*4600^3) +
      13*1.0001*4600^5/(0.74*(0.0001/1.0001))*(2:ℝ)^(-98:ℤ) < 0.000007 := by
  norm_num

theorem ap_error_on_halfline {L : ℝ} (hL : 4600 ≤ L) :
    0.2925/(0.74*√L) < 0.00583 := by
  have hs := Real.sq_sqrt (show 0 ≤ L by linarith)
  have h : 67.8 ≤ √L := by nlinarith [Real.sqrt_nonneg L]
  apply (div_lt_iff₀ (show 0 < 0.74 * √L by linarith)).2
  linarith

/-- Combining the six normalized estimates gives the stronger margin printed
in the last display. Each upstream sieve estimate is an explicit premise. -/
theorem halfline_margin {ratio m₀ m₁ m₂ ap switched residual : ℝ}
    (hsieve : m₀ - m₁ - m₂ - ap - switched - residual ≤ ratio)
    (h₀ : 11.2273 < m₀) (h₁ : m₁ ≤ 9.0704) (h₂ : m₂ ≤ 2.1090)
    (hap : ap ≤ 0.00583) (hsw : switched ≤ 0.000007)
    (hres : residual ≤ 0.0000003) : 0.0420627 < ratio := by linarith


/-- Continuous value of log(1+x)/x at the origin. -/
noncomputable def logSlope (x : ℝ) : ℝ := if x = 0 then 1 else log (1+x)/x

/-- G after cancelling x(H−x) as in the five-point quadrature. -/
noncomputable def sample (j H x : ℝ) : ℝ :=
  logSlope x/(2+x) *
    (logSlope ((H-x)/(3+x))/(3+x) + j*logSlope (H-x))

private theorem slope_bounds {a b x : ℝ} (hx : 0 < x)
    (h : a*x < log (1+x) ∧ log (1+x) < b*x) :
    a < logSlope x ∧ logSlope x < b := by
  simp only [logSlope, ite_eq_right hx.ne']
  exact ⟨(lt_div_iff₀ hx).2 h.1, (div_lt_iff₀ hx).2 h.2⟩

local macro "bound_slope " x:term " scale " k:num : tactic =>
  `(tactic| (apply slope_bounds (by norm_num)
             bound_log (((1+($x))-2^($k : ℕ))/((1+($x))+2^($k : ℕ))) scale $k))

private theorem logSlope_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ logSlope x := by
  unfold logSlope
  split_ifs
  · norm_num
  · exact div_nonneg (log_nonneg (by linarith)) h

private theorem sample_le {a b c a' b' c' d e j : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hj : 0 ≤ j) :
    a/d * (b/e + j*c) ≤ a'/d * (b'/e + j*c') := by
  apply mul_le_mul (div_le_div_of_nonneg_right ha hd)
    (add_le_add (div_le_div_of_nonneg_right hb he) (mul_le_mul_of_nonneg_left hc hj))
    (by positivity)
  exact div_nonneg (ha₀.trans ha) hd

private theorem sample_two_sevenths : 0.09115 < sample 0 (0.4786 / 0.089 - 4) (1226/3115 : ℝ) := by
  have hx : 0.8432237 < logSlope (1226/3115 : ℝ) ∧ logSlope (1226/3115 : ℝ) < 0.8432240 := by
    bound_slope (1226/3115 : ℝ) scale 0
  have hb : 0.8780963 < logSlope (3065/10571 : ℝ) ∧ logSlope (3065/10571 : ℝ) < 0.8780966 := by
    bound_slope (3065/10571 : ℝ) scale 0
  have hc : 0.6962650 < logSlope (613/623 : ℝ) ∧ logSlope (613/623 : ℝ) < 0.6962653 := by
    bound_slope (613/623 : ℝ) scale 0
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (1226/3115 : ℝ)) / (3 + (1226/3115 : ℝ)) = (3065/10571 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (1226/3115 : ℝ) = (613/623 : ℝ) by norm_num]
  calc
    _ < 0.8432237/(2+(1226/3115 : ℝ)) * (0.8780963/(3+(1226/3115 : ℝ)) + 0*0.6962650) := by norm_num
    _ ≤ _ := sample_le hx.1.le hb.1.le hc.1.le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

private theorem sample_five_sevenths : 0.05585 < sample 0 (0.4786 / 0.089 - 4) (613/623 : ℝ) := by
  have hx : 0.6962650 < logSlope (613/623 : ℝ) ∧ logSlope (613/623 : ℝ) < 0.6962653 := by
    bound_slope (613/623 : ℝ) scale 0
  have hb : 0.9536340 < logSlope (613/6205 : ℝ) ∧ logSlope (613/6205 : ℝ) < 0.9536343 := by
    bound_slope (613/6205 : ℝ) scale 0
  have hc : 0.8432237 < logSlope (1226/3115 : ℝ) ∧ logSlope (1226/3115 : ℝ) < 0.8432240 := by
    bound_slope (1226/3115 : ℝ) scale 0
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (613/623 : ℝ)) / (3 + (613/623 : ℝ)) = (613/6205 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (613/623 : ℝ) = (1226/3115 : ℝ) by norm_num]
  calc
    _ < 0.6962650/(2+(613/623 : ℝ)) * (0.9536340/(3+(613/623 : ℝ)) + 0*0.8432237) := by norm_num
    _ ≤ _ := sample_le hx.1.le hb.1.le hc.1.le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

private theorem sample_zero : sample 1 (0.4786 / 0.089 - 4) (0/1 : ℝ) < 0.45152 := by
  have hx : logSlope (0/1 : ℝ) = 1 := by norm_num [logSlope]
  have hb : 0.8229346 < logSlope (613/1335 : ℝ) ∧ logSlope (613/1335 : ℝ) < 0.8229349 := by
    bound_slope (613/1335 : ℝ) scale 0
  have hc : 0.6287067 < logSlope (613/445 : ℝ) ∧ logSlope (613/445 : ℝ) < 0.6287070 := by
    bound_slope (613/445 : ℝ) scale 1
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (0/1 : ℝ)) / (3 + (0/1 : ℝ)) = (613/1335 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (0/1 : ℝ) = (613/445 : ℝ) by norm_num]
  calc
    _ ≤ 1/(2+(0/1 : ℝ)) * (0.8229349/(3+(0/1 : ℝ)) + 1*0.6287070) := by
      apply sample_le hx.le hb.2.le hc.2.le
      all_goals first | exact logSlope_nonneg (by norm_num) | norm_num
    _ < _ := by norm_num

private theorem sample_midpoint : sample 1 (0.4786 / 0.089 - 4) (613/890 : ℝ) < 0.28559 := by
  have hx : 0.7607784 < logSlope (613/890 : ℝ) ∧ logSlope (613/890 : ℝ) < 0.7607787 := by
    bound_slope (613/890 : ℝ) scale 0
  have hb : 0.9168445 < logSlope (613/3283 : ℝ) ∧ logSlope (613/3283 : ℝ) < 0.9168448 := by
    bound_slope (613/3283 : ℝ) scale 0
  have hc : 0.7607784 < logSlope (613/890 : ℝ) ∧ logSlope (613/890 : ℝ) < 0.7607787 := by
    bound_slope (613/890 : ℝ) scale 0
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (613/890 : ℝ)) / (3 + (613/890 : ℝ)) = (613/3283 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (613/890 : ℝ) = (613/890 : ℝ) by norm_num]
  calc
    _ ≤ 0.7607787/(2+(613/890 : ℝ)) * (0.9168448/(3+(613/890 : ℝ)) + 1*0.7607787) := by
      apply sample_le hx.2.le hb.2.le hc.2.le
      all_goals first | exact logSlope_nonneg (by norm_num) | norm_num
    _ < _ := by norm_num

private theorem sample_right : sample 1 (0.4786 / 0.089 - 4) (613/445 : ℝ) < 0.22867 := by
  have hx : 0.6287067 < logSlope (613/445 : ℝ) ∧ logSlope (613/445 : ℝ) < 0.6287070 := by
    bound_slope (613/445 : ℝ) scale 1
  have hb : logSlope (0/1 : ℝ) = 1 := by norm_num [logSlope]
  have hc : logSlope (0/1 : ℝ) = 1 := by norm_num [logSlope]
  unfold sample
  rw [show ((0.4786 / 0.089 - 4 : ℝ) - (613/445 : ℝ)) / (3 + (613/445 : ℝ)) = (0/1 : ℝ) by norm_num,
      show (0.4786 / 0.089 - 4 : ℝ) - (613/445 : ℝ) = (0/1 : ℝ) by norm_num]
  calc
    _ ≤ 0.6287070/(2+(613/445 : ℝ)) * (1/(3+(613/445 : ℝ)) + 1*1) := by
      apply sample_le hx.2.le hb.le hc.le
      all_goals first | exact logSlope_nonneg (by norm_num) | norm_num
    _ < _ := by norm_num

/-- Kernel-checked values of the two lower samples and three upper samples.
The only input needed to deduce the two integral estimates is the pair of
quadrature inequalities. -/
theorem five_point_integral_bounds {I₀ I₁ : ℝ}
    (lower : (0.4786 / 0.089 - 4)^3 / 12 *
      (sample 0 (0.4786 / 0.089 - 4) (2*(0.4786 / 0.089 - 4)/7) +
       sample 0 (0.4786 / 0.089 - 4) (5*(0.4786 / 0.089 - 4)/7)) ≤ I₀)
    (upper : I₁ ≤ (0.4786 / 0.089 - 4)^3 / 60 *
      (sample 1 (0.4786 / 0.089 - 4) 0 +
      8 * sample 1 (0.4786 / 0.089 - 4) ((0.4786 / 0.089 - 4)/2) +
      sample 1 (0.4786 / 0.089 - 4) (0.4786 / 0.089 - 4))) :
    0.0320 < I₀ ∧ I₁ < 0.1292 := by
  have h₁ := sample_two_sevenths
  have h₂ := sample_five_sevenths
  have h₃ := sample_zero
  have h₄ := sample_midpoint
  have h₅ := sample_right
  norm_num at h₁ h₂ h₃ h₄ h₅ lower upper
  constructor <;> linarith


/-- Even moments of the normalized symmetric quadratic weight, integrated
over the positive half by symmetry. -/
theorem quadratic_weight_moment (n : ℕ) :
    (∫ x in (0:ℝ)..1, (3/2)*(1-x^2)*x^(2*n)) =
      3/((2*(n:ℝ)+1)*(2*n+3)) := by
  calc
    _ = (3/2) * ((∫ x in (0:ℝ)..1, x^(2*n)) -
           (∫ x in (0:ℝ)..1, x^(2*n+2))) := by
      rw [← intervalIntegral.integral_sub (f := fun x : ℝ => x^(2*n))
          (g := fun x : ℝ => x^(2*n+2))
          ((continuous_pow _).intervalIntegrable _ _)
          ((continuous_pow _).intervalIntegrable _ _),
          ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [pow_add]
      ring
    _ = _ := by
      simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring

/-- The lower two nodes and the upper three nodes bracket every even
moment. This controls each coefficient of the hyperbolic cosine series. -/
theorem quadrature_moment_sandwich (n : ℕ) :
    (9/49 : ℝ)^n ≤ 3/((2*(n:ℝ)+1)*(2*n+3)) ∧
    3/((2*(n:ℝ)+1)*(2*n+3)) ≤ (if n=0 then 1 else 1/5) := by
  constructor
  · induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      calc
        _ ≤ 3/((2*(n:ℝ)+1)*(2*n+3)) * (9/49) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ _ := by
          push_cast
          field_simp
          nlinarith [sq_nonneg (n:ℝ)]
  · cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (n:ℝ)]

end ChenSections.UpperPositivity

