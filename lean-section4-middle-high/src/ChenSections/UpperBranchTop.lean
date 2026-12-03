import ChenSections.Assembly
import ChenSections.UpperBranchWide
import ChenSections.SharedWindowsTailModThree

namespace ChenSections.UpperBranchTop
open Real Finset Manuscript UpperSupportProof UpperBranchRawAP

/-- The published ordinary and switched numerical margins using the
uniform reduced-residue-class estimate. The modulus-three partition
supplies the total-prime estimate about the same center. -/
theorem section_three_precise (hpsi : IntegratedPsiBound) {center : ℝ → ℝ} (hAP : UniformAP center)
    (N : ℕ) (he : Even N) (hL : 4600≤log N) :
    (11.2273-9.0704-0.00583)*upperScale N < upperOrdinaryDifference N ∧
      upperSwitchedHalfCharge N ≤ (2.1090+0.000007)*upperScale N := by
  have hn : N≠0 := by rintro rfl; norm_num at hL
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h2 : N≠2 := by rintro rfl; norm_num at hL; linarith [log_two_lt_d9]
  have hNp : ¬N.Prime := by
    intro hh
    have h := (Nat.dvd_prime hh).mp (even_iff_two_dvd.mp he)
    omega
  have hc := TailConductor.prime_center_from_mod_three hAP N (Nat.pos_of_ne_zero hn) hL
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hN0,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hN0]; congr 1; ring
  unfold upperOrdinaryDifference upperSwitchedHalfCharge upperScale
  rw [hz,hy]
  constructor
  · rw [show log (N:ℝ)/3=(1/3)*log N by ring]
    apply UpperBranchFlexible.ordinary_with_error hpsi N hn he rfl hL 0.36 0.00583
      (by norm_num) (by norm_num) (by norm_num)
    intro d hd hcop
    exact ordinary_ap_coarse hAP hn hNp he hL (mem_Icc.mp hd).1
      (UpperBranchWide.modulus_sq_le hL (mem_Icc.mp hd).2) hcop hc
  · rw [show (2.1090:ℝ)=2.109 by norm_num]
    exact UpperBranchFinal.switched_estimate hpsi N hn he rfl hL
      (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      (fun _ _ hx _ hr hrx => switched_endpoint hAP hL hx hr hrx)

theorem upper_proposition_of_uniform_AP (hpsi : IntegratedPsiBound)
    {center : ℝ → ℝ} (hAP : UniformAP center) : UpperProposition :=
  upper_proposition_of_sieve_bounds (fun N he hL => (section_three_precise hpsi hAP N he hL).1)
    (fun N he hL => (section_three_precise hpsi hAP N he hL).2)

/-- The relaxed nonprincipal character bounds 4.2 and 5 still prove
the exact upper-range proposition with coefficient 0.0059. -/
theorem upper_proposition_of_character_bounds (hpsi : IntegratedPsiBound)
    (hchar : UpperBranchWide.NonprincipalPrimeBounds) : UpperProposition := by
  intro N he hL
  obtain ⟨ho,hw⟩ := UpperBranchWide.section_three_bounds hpsi hchar N he hL
  change (11.2273-9.0704-0.0402)*upperScale N < upperOrdinaryDifference N at ho
  change upperSwitchedHalfCharge N ≤ (2.1090+0.000007)*upperScale N at hw
  obtain ⟨hz,hy,hcube⟩ := UpperSupport.tail_cutoffs N hL
  have hc := UpperSupport.tail_chen N _ _ hz hy hcube.ge
  change upperOrdinaryDifference N - upperSwitchedHalfCharge N -
    2*N / (N:ℝ)^(0.089:ℝ) - (N:ℝ)^(1/3:ℝ) - 1 ≤ ((countedPrimes N).card:ℝ) at hc
  have hr := upperResidual_lt N hL
  unfold upperResidual at hr
  have hs : 0 ≤ upperScale N := div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _))
    (sq_nonneg _)
  have hnet : 0.0059*upperScale N < (countedPrimes N).card := by linarith only [hs,ho,hw,hr,hc]
  simpa only [upperScale,div_eq_mul_inv,mul_assoc] using hnet

end ChenSections.UpperBranchTop
