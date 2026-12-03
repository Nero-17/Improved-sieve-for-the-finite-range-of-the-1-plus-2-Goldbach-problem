import ChenSections.UpperSupportProof

namespace ChenSections.UpperSupportProof

noncomputable section

/-- A uniform two-sided error independent of the upper endpoint,
for passing to the Mertens constant. Both sums use the left-limit
convention, including when either endpoint is a prime power. -/
theorem mangoldt_harmonic_interval_abs (hpsi : IntegratedPsiBound) (u v : ℝ)
    (hu : 23 ≤ u) (huv : u ≤ v) :
    |weightedMangoldt u v - Real.log (Real.log v / Real.log u)| ≤
      2*u^(-1/4:ℝ)/Real.log u := by
  obtain ⟨c,herr⟩ := hpsi
  have hecont : ContinuousOn (integratedError c) (Set.Icc u v) := by
    unfold integratedError
    apply (integratedPsi_cont u v).sub
    fun_prop
  have hplus := kernelDD_integral_bound _ u v hu huv hecont
    (fun t ht => (abs_le.mp (herr t ht)).2)
  have hminus := kernelDD_integral_bound (fun t => -integratedError c t) u v hu huv hecont.neg
    (fun t ht => neg_le_of_neg_le (abs_le.mp (herr t ht)).1)
  simp only [mul_neg,intervalIntegral.integral_neg] at hminus
  have hv := hu.trans huv
  have hlogu := Real.log_pos (show 1<u by linarith)
  have hlogv := Real.log_pos (show 1<v by linarith)
  have hloguv := Real.log_le_log (show 0<u by linarith) huv
  have hquarter : v^(-1/4:ℝ)/Real.log v ≤ u^(-1/4:ℝ)/Real.log u :=
    div_le_div₀ (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_rpow_of_nonpos (by linarith) huv (by norm_num)) hlogu hloguv
  have hhalf (t : ℝ) (ht : 23 ≤ t) : t^(-1/2:ℝ)/Real.log t ≤ t^(-1/4:ℝ)/Real.log t :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      (Real.log_nonneg (by linarith))
  have hn : 0 ≤ u^(-1/4:ℝ)/Real.log u := div_nonneg (Real.rpow_nonneg (by linarith) _) hlogu.le
  have hu' := hhalf u hu
  have hv' := (hhalf v hv).trans hquarter
  obtain ⟨eul,euu⟩ := corrected_endpoint_bound c u hu herr
  obtain ⟨evl,evu⟩ := corrected_endpoint_bound c v hv herr
  rw [twice_partial_summation c u v (by linarith) huv,abs_le]
  simp only [div_eq_mul_inv] at hplus hminus hn hquarter hu' hv' eul euu evl evu ⊢
  constructor <;> linarith only [hplus,hminus,hn,hquarter,hu',hv',eul,euu,evl,evu]

end
end ChenSections.UpperSupportProof
