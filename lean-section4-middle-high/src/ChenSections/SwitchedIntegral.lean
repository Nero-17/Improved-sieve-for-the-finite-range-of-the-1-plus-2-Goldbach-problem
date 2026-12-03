import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3. Integrating the pointwise eighth-order bound for c(a,b). -/
namespace ChenSections.SwitchedIntegral

open Finset Real MeasureTheory Set
open scoped Interval
noncomputable section

private def coefficient (n : ℕ) : ℝ :=
  log 2 - ∑ j ∈ range n, (3 / 2 : ℝ) ^ (j + 1) / (j + 1)

private def polynomial (u : ℝ) :=
  ∑ i ∈ range 8, coefficient (i+1) * u^i

private theorem eighth_negative : coefficient 8 < 0 := by
  have h := Real.log_two_lt_d9
  norm_num [coefficient, sum_range_succ]
  linarith

private theorem finite_expansion (u : ℝ) :
    (1-u)*(log 2 + u*polynomial u) =
    log 2 - (∑ j ∈ range 8, ((3/2)*u)^(j+1)/(j+1)) - coefficient 8*u^9 := by
  norm_num [polynomial, coefficient, sum_range_succ]
  ring

theorem integrand_le {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3) :
    log (2-3*u)/(u*(1-u)) ≤ log 2/u + polynomial u := by
  have hx : 0 ≤ 3 / 2 * u := by positivity
  have hx' : (3 / 2 : ℝ) * u < 1 := by linarith
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := 3/2*u) (by simpa [abs_of_nonneg hx] using hx')
  have hle := hsum.summable.sum_le_tsum (range 8) (fun n _ => by positivity)
  rw [hsum.tsum_eq] at hle
  have hlog : log (2-3*u) = log 2 + log (1-3/2*u) := by
    rw [show 2-3*u = 2*(1-3/2*u) by ring, Real.log_mul (by norm_num) (by linarith)]
  have hrem : coefficient 8 * u^9 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg eighth_negative.le (by positivity)
  apply (div_le_iff₀ (mul_pos hu (by linarith))).mpr
  rw [hlog, show (log 2/u + polynomial u) * (u*(1-u)) =
      (1-u)*(log 2 + u*polynomial u) by field_simp, finite_expansion]
  linarith

theorem integral_le_eight_terms {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∫ u in a..b, log (2-3*u)/(u*(1-u))) ≤
    log 2 * log (b/a) + ∑ i ∈ range 8,
      (log 2 - ∑ j ∈ range (i+1), (3/2 : ℝ)^(j+1)/(j+1)) *
      ((b^(i+1)-a^(i+1))/(i+1)) := by
  have hpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x ∧ x ≤ 1/3 := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1, hx.2.trans hb⟩
  have hc : ContinuousOn (fun u : ℝ => log (2-3*u)/(u*(1-u))) (uIcc a b) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro x hx
      obtain ⟨_, h⟩ := hpos x hx
      linarith
    · fun_prop
    · intro x hx
      obtain ⟨h₀, h₁⟩ := hpos x hx
      exact mul_ne_zero h₀.ne' (by linarith)
  have hlog : ContinuousOn (fun u : ℝ => log 2/u) (uIcc a b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hpos x hx).1.ne')
  have hpoly : Continuous polynomial := by unfold polynomial; fun_prop
  calc
    _ ≤ ∫ u in a..b, log 2/u + polynomial u :=
      intervalIntegral.integral_mono_on hab hc.intervalIntegrable
        (hlog.add hpoly.continuousOn).intervalIntegrable (fun u hu =>
          integrand_le (ha.trans_le hu.1) (hu.2.trans hb))
    _ = _ := by
      rw [intervalIntegral.integral_add hlog.intervalIntegrable (hpoly.intervalIntegrable a b)]
      have hid : (fun x : ℝ => log 2 / x) = fun x => log 2 * (1 / x) := by funext; ring
      rw [hid, intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans_le hab)]
      congr 1
      unfold polynomial
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        (show Continuous (fun u : ℝ => coefficient (i+1)*u^i) by fun_prop).intervalIntegrable ..)]
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      rfl

/-- The unextended inner integral for the ordered pair of long primes.
Its upper endpoint is half the available logarithmic length. -/
theorem inner_integral {L u : ℝ} (hL : 0 < L) (hu : u ≤ 1/3) :
    (∫ v in L/3..(L*(1-u)/2), 1/(v*(L*(1-u)-v))) =
      log (2-3*u)/(L*(1-u)) := by
  have ht : 0 < L*(1-u) := mul_pos hL (by linarith)
  have hab : L/3 ≤ L*(1-u)/2 := by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hu)]
  have hin (x : ℝ) (hx : x ∈ uIcc (L/3) (L*(1-u)/2)) :
      0 < x ∧ 0 < L*(1-u)-x := by
    rw [uIcc_of_le hab] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hderiv (x : ℝ) (hx : x ∈ uIcc (L/3) (L*(1-u)/2)) :
      HasDerivAt (fun t : ℝ => (log t - log (L*(1-u)-t))/(L*(1-u)))
        (1/(x*(L*(1-u)-x))) x := by
    obtain ⟨hx₁,hx₂⟩ := hin x hx
    have hd := ((Real.hasDerivAt_log hx₁.ne').sub
      (((hasDerivAt_id x).const_sub (L*(1-u))).log hx₂.ne')).div_const (L*(1-u))
    have hunit : 0 < 1-u := by linarith
    convert hd using 1 <;> dsimp
    field_simp [hx₁.ne',hx₂.ne',ht.ne',hunit.ne',hL.ne']
    ring
  have hc : ContinuousOn (fun x : ℝ => 1/(x*(L*(1-u)-x))) (uIcc (L/3) (L*(1-u)/2)) :=
    continuousOn_const.div (by fun_prop) (fun x hx => mul_ne_zero (hin x hx).1.ne' (hin x hx).2.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  rw [show L*(1-u)-L*(1-u)/2 = L*(1-u)/2 by ring, sub_self, zero_div, zero_sub]
  have hrem : 0 < L*(1-u)-L/3 := by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hu)]
  have heq : (L*(1-u)-L/3)/(L/3) = 2-3*u := by field_simp; ring
  rw [← heq, Real.log_div hrem.ne' (by positivity)]
  ring

private theorem outer_deriv {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) :
    HasDerivAt (fun x : ℝ => log (2-3*x)/(1-x))
      (((-3/(2-3*u))*(1-u) + log (2-3*u))/(1-u)^2) u := by
  have hp : 0 < 2-3*u := by linarith [hu.2]
  have hq : 0 < 1-u := by linarith [hu.2]
  have hd := ((((hasDerivAt_id u).const_mul 3).const_sub 2).log hp.ne').div
    ((hasDerivAt_id u).const_sub 1) hq.ne'
  convert hd using 1 <;> first | rfl | simp

/-- The unextended inner integral, multiplied by L, decreases with log q/L.
This gives the endpoint and variation control for the outer prime sum. -/
theorem outer_weight_antitone : AntitoneOn
    (fun u : ℝ => log (2-3*u)/(1-u)) (Icc (0:ℝ) (1/3)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
  · exact fun u hu => (outer_deriv hu).continuousAt.continuousWithinAt
  · exact fun u hu => (outer_deriv (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hi : u ∈ Icc (0:ℝ) (1/3) := interior_subset hu
    rw [(outer_deriv hi).deriv]
    have hp : 0 < 2-3*u := by linarith [hi.2]
    have hlog := Real.log_le_sub_one_of_pos hp
    have hr : 1 ≤ 3*(1-u)/(2-3*u) := (le_div_iff₀ hp).mpr (by linarith)
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [show (-3/(2-3*u))*(1-u) = -(3*(1-u)/(2-3*u)) by ring]
    linarith [hi.1]

theorem outer_weight_range {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) :
    0 ≤ log (2-3*u)/(1-u) ∧ log (2-3*u)/(1-u) ≤ 1 := by
  constructor
  · exact div_nonneg (Real.log_nonneg (by linarith [hu.2])) (by linarith [hu.2])
  · have h := outer_weight_antitone (show (0:ℝ) ∈ Icc 0 (1/3:ℝ) by constructor <;> norm_num) hu hu.1
    norm_num at h
    linarith [Real.log_two_lt_d9]

end
end ChenSections.SwitchedIntegral
