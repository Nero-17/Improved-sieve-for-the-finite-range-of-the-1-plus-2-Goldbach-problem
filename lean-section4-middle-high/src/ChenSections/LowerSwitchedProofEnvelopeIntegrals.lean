import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite-interval primitives for both branches of each Fourier
envelope, including the logarithm needed for the Poisson shift. -/

namespace ChenSections.LowerSwitchedProofEnvelopeIntegrals
open Real Set MeasureTheory
open scoped Interval
noncomputable section

private theorem log_ratio_deriv {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => log (x/T)) t⁻¹ t := by
  have hd := (Real.hasDerivAt_log (div_ne_zero ht.ne' hT.ne')).comp t ((hasDerivAt_id t).div_const T)
  convert hd using 1 <;> first | rfl | field_simp [ht.ne',hT.ne']

theorem four_integrals {T a b : ℝ} (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1/t) = log (b/a) ∧
    (∫ t in a..b, 1/t^2) = 1/a-1/b ∧
    (∫ t in a..b, log (t/T)/t) = (log (b/T)^2-log (a/T)^2)/2 ∧
    (∫ t in a..b, log (t/T)/t^2) = (1+log (a/T))/a-(1+log (b/T))/b := by
  have ht (t) (h : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at h; exact ha.trans_le h.1
  have hlog : ContinuousOn (fun t : ℝ => log (t/T)) (Set.uIcc a b) :=
    (continuousOn_id.div_const T).log (fun t h => div_ne_zero (ht t h).ne' hT.ne')
  have hC (k : ℕ) : ContinuousOn (fun t : ℝ => 1/t^k) (Set.uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow k) (fun t h => pow_ne_zero _ (ht t h).ne')
  have hD (k : ℕ) : ContinuousOn (fun t : ℝ => log (t/T)/t^k) (Set.uIcc a b) :=
    hlog.div (continuousOn_id.pow k) (fun t h => pow_ne_zero _ (ht t h).ne')
  have hb := ha.trans_le hab
  refine ⟨?_,?_,?_,?_⟩
  · have H (t) (h : t ∈ Set.uIcc a b) : HasDerivAt log (1/t) t := by
      simpa only [one_div] using Real.hasDerivAt_log (ht t h).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (by simpa only [pow_one] using (hC 1).intervalIntegrable (μ:=volume)),
      Real.log_div hb.ne' ha.ne']
  · have H (t) (h : t ∈ Set.uIcc a b) : HasDerivAt (fun x : ℝ => -1/x) (1/t^2) t := by
      convert (hasDerivAt_const t (-1:ℝ)).div (hasDerivAt_id t) (ht t h).ne' using 1 <;> first | rfl | simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (hC 2).intervalIntegrable]
    ring
  · have H (t) (h : t ∈ Set.uIcc a b) : HasDerivAt (fun x : ℝ => log (x/T)^2/2) (log (t/T)/t) t := by
      convert ((log_ratio_deriv hT (ht t h)).pow 2).div_const 2 using 1 <;> first | rfl | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (by simpa only [pow_one] using (hD 1).intervalIntegrable (μ:=volume))]
    ring
  · have H (t) (h : t ∈ Set.uIcc a b) : HasDerivAt (fun x : ℝ => -(1+log (x/T))/x) (log (t/T)/t^2) t := by
      have hd := ((log_ratio_deriv hT (ht t h)).const_add 1).neg.div (hasDerivAt_id t) (ht t h).ne'
      convert hd using 1 <;> first | rfl | (simp only [id_eq,Pi.neg_apply]; field_simp [(ht t h).ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (hD 2).intervalIntegrable]
    ring

end
end ChenSections.LowerSwitchedProofEnvelopeIntegrals
