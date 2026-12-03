import ChenSections.IntegratedZetaContour
import ChenSections.IntegratedZetaPartialFractions
import ChenSections.IntegratedZetaSpectralBounds
import ChenSections.UpperSupportProofZeroInverse
import ChenSections.UpperSupportProofTrivialSeries
import Zeta.Hadamard.CartanMinModulus

namespace ChenSections.IntegratedZetaPerron

open Complex MeasureTheory
open UpperSupportProof

noncomputable section

private def perronFactor (x t : ℝ) : ℂ :=
  (x : ℂ) ^ (perronLine t + 1) / (perronLine t * (perronLine t + 1))

private theorem factor_integrable {x : ℝ} (hx : 0 < x) : Integrable (perronFactor x) := by
  have hcontinuous : Continuous (perronFactor x) := by
    have hbase : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have line : Continuous perronLine := by unfold perronLine; fun_prop
    have exponent : Continuous (fun t : ℝ => perronLine t + 1) := line.add continuous_const
    have numerator : Continuous (fun t : ℝ => (x : ℂ) ^ (perronLine t + 1)) :=
      exponent.const_cpow (Or.inl hbase)
    have denominator : Continuous (fun t : ℝ => perronLine t * (perronLine t + 1)) :=
      line.mul exponent
    unfold perronFactor
    refine numerator.div denominator fun t => ?_
    apply mul_ne_zero <;> intro h <;>
      have hre := congrArg Complex.re h <;> norm_num [Complex.add_re] at hre
  apply (perron_kernel_integrable.norm.const_mul (x ^ (3 : ℝ))).mono' hcontinuous.aestronglyMeasurable
  filter_upwards with t
  have hpow : (perronLine t + 1).re = 3 := by norm_num [Complex.add_re]
  simp only [perronFactor, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hx, hpow]
  rw [div_eq_mul_one_div]

private theorem factor_times_pair {ρ : ℂ} (hρ : ρ.re ≤ 1) (hne : ρ ≠ 0) (x t : ℝ) :
    perronFactor x t * hadamardPair ρ (perronLine t) = spectralTerm x ρ t := by
  have hline : perronLine t ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    norm_num at hre
  have hnext : perronLine t + 1 ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    norm_num [Complex.add_re] at hre
  have hsub : perronLine t - ρ ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    norm_num [Complex.sub_re] at hre
    linarith
  unfold perronFactor hadamardPair spectralTerm
  field_simp [hline, hnext, hsub, hne]
  ring

private theorem xi_re_lt (i : RiemannXiZerosIndex) : (riemannXiZeros i).re ≤ 1 :=
  (riemannXiZeros_re_lt_one i).le

private theorem xi_succ_ne_zero (i : RiemannXiZerosIndex) : riemannXiZeros i + 1 ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [riemannXiZeros_re_pos i]

private theorem xi_mass_summable : Summable (fun i => spectralMass (riemannXiZeros i)) := by
  have hs := summable_inv_norm_rpow_riemannXiZeros (p := (3/2 : ℝ)) (by norm_num)
  exact (hs.mul_left (Real.sqrt 2)).congr fun i => (spectralMass_eq (riemannXiZeros_ne_zero i)).symm

private theorem trivial_re_lt (i : ℕ) : (zeta_trivial_root i).re ≤ 1 := by
  norm_num [zeta_trivial_root, Complex.mul_re, Complex.add_re]
  linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem trivial_ne_zero (i : ℕ) : zeta_trivial_root i ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  norm_num [zeta_trivial_root, Complex.mul_re, Complex.add_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem trivial_succ_ne_zero (i : ℕ) : zeta_trivial_root i + 1 ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  norm_num [zeta_trivial_root, Complex.mul_re, Complex.add_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem trivial_mass_summable : Summable (fun i => spectralMass (zeta_trivial_root i)) := by
  have hs : Summable (fun i : ℕ => ‖(zeta_trivial_root i)⁻¹‖ ^ (3/2 : ℝ)) :=
    trivialZero_norm_summable
  exact (hs.mul_left (Real.sqrt 2)).congr fun i => (spectralMass_eq (trivial_ne_zero i)).symm

private theorem spectral_inverse {ρ : ℂ} (hρ : ρ.re ≤ 1) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ + 1 ≠ 0) {x : ℝ} (hx : 1 < x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, spectralTerm x ρ t) =
      ((x : ℂ) ^ (ρ + 1) - 1) / (ρ * (ρ + 1)) := by
  have heq (t : ℝ) : spectralTerm x ρ t = perronFactor x t *
      ((perronLine t - ρ)⁻¹ + ρ⁻¹) := by
    rw [← factor_times_pair hρ hρ0]
    simp only [hadamardPair, one_div]
  simp_rw [heq]
  exact zero_inverse ρ hρ0 hρ1 (by linarith) x hx

private theorem spectral_family_inverse {ι : Type*} [Countable ι] (zeros : ι → ℂ)
    (hρ : ∀ i, (zeros i).re ≤ 1) (hρ0 : ∀ i, zeros i ≠ 0) (hρ1 : ∀ i, zeros i + 1 ≠ 0)
    (hmass : Summable (fun i => spectralMass (zeros i))) {x : ℝ} (hx : 1 < x) :
    HasSum (fun i => ((x : ℂ) ^ (zeros i + 1) - 1) / (zeros i * (zeros i + 1)))
      ((1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ∑' i, spectralTerm x (zeros i) t)) := by
  have hs := spectral_hasSum_integrals zeros hρ hρ0 hmass (by linarith : 0 < x)
  have hscaled := hs.mul_left (((1 / (2 * Real.pi) : ℝ) : ℂ))
  simp only [← Complex.real_smul] at hscaled
  have heq (i : ι) := spectral_inverse (hρ i) (hρ0 i) (hρ1 i) hx
  simpa only [heq] using hscaled

private theorem integrand_decomposition (x t : ℝ) (ht : t ≠ 0) :
    zetaPerronIntegrand x (perronLine t) =
      zeta_linear_coefficient * perronFactor x t + spectralTerm x 1 t -
      (∑' i : RiemannXiZerosIndex, spectralTerm x (riemannXiZeros i) t) -
      (∑' k : ℕ, spectralTerm x (zeta_trivial_root k) t) := by
  calc
    _ = perronFactor x t * (-logDeriv riemannZeta (perronLine t)) := by
      unfold zetaPerronIntegrand perronFactor
      ring
    _ = _ := by
      rw [neg_logDeriv_zeta_hadamard t ht, mul_sub, mul_sub, mul_add, ← tsum_mul_left, ← tsum_mul_left]
      simp_rw [factor_times_pair (by simp : (1 : ℂ).re ≤ 1) (by norm_num : (1 : ℂ) ≠ 0),
        factor_times_pair (xi_re_lt _) (riemannXiZeros_ne_zero _),
        factor_times_pair (trivial_re_lt _) (trivial_ne_zero _)]
      ring

private theorem integrated_hadamard {x : ℝ} (hx : 1 < x) :
    (integratedPsi x : ℂ) = zeta_linear_coefficient * ((x - 1 : ℝ) : ℂ) + ((x : ℂ)^2 - 1)/2 -
      (∑' i : RiemannXiZerosIndex,
        (((x : ℂ) ^ (riemannXiZeros i + 1) - 1) / (riemannXiZeros i * (riemannXiZeros i + 1)))) -
      (∑' k : ℕ,
        (((x : ℂ) ^ (zeta_trivial_root k + 1) - 1) / (zeta_trivial_root k * (zeta_trivial_root k + 1)))) := by
  have hx0 : 0 < x := by linarith
  have hconstant := (factor_integrable hx0).const_mul zeta_linear_coefficient
  have hpole := spectralTerm_integrable hx0 (by norm_num : (1 : ℂ).re ≤ 1) (by norm_num)
  have hnon := spectral_series_integrable riemannXiZeros xi_re_lt riemannXiZeros_ne_zero xi_mass_summable hx0
  have htrivial := spectral_series_integrable zeta_trivial_root trivial_re_lt trivial_ne_zero trivial_mass_summable hx0
  have hinvxi := spectral_family_inverse riemannXiZeros xi_re_lt riemannXiZeros_ne_zero
    xi_succ_ne_zero xi_mass_summable hx
  have hinvtrivial := spectral_family_inverse zeta_trivial_root trivial_re_lt trivial_ne_zero
    trivial_succ_ne_zero trivial_mass_summable hx
  have hnonzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    have hsingleton : {t : ℝ | ¬ t ≠ 0} = {0} := by
      ext t
      simp
    rw [hsingleton, measure_singleton]
  rw [← IntegratedZetaContour.integrated_psi_as_perron hx0]
  rw [integral_congr_ae (by
    filter_upwards [hnonzero] with t ht
    exact integrand_decomposition x t ht)]
  have hsub₁ := integral_sub (hconstant.add hpole) hnon
  have hsub₂ := integral_sub ((hconstant.add hpole).sub hnon) htrivial
  have hadd := integral_add hconstant hpole
  simp only [Pi.add_apply, Pi.sub_apply] at hsub₁ hsub₂ hadd
  rw [hsub₂, hsub₁, hadd, integral_const_mul]
  simp only [smul_sub, smul_add]
  rw [← mul_smul_comm, show (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, perronFactor x t) =
    ((x - 1 : ℝ) : ℂ) from pure_perron_inverse x hx,
    spectral_inverse (by norm_num : (1 : ℂ).re ≤ 1) (by norm_num) (by norm_num) hx,
    ← hinvxi.tsum_eq, ← hinvtrivial.tsum_eq]
  norm_num [Complex.cpow_ofNat]

private theorem trivial_terms_summable {x : ℝ} (hx : 1 < x) :
    Summable (fun k : ℕ =>
      (x : ℂ) ^ (zeta_trivial_root k + 1) / (zeta_trivial_root k * (zeta_trivial_root k + 1))) := by
  have heq (k : ℕ) :
      (x : ℂ) ^ (zeta_trivial_root k + 1) / (zeta_trivial_root k * (zeta_trivial_root k + 1)) =
      (trivialZeroTerm x k : ℂ) := trivialZero_complex_term x hx k
  apply summable_norm_iff.mp
  simp_rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact (trivialZero_absolute_sum x hx).1

theorem integrated_psi_explicit [GeneralizedRiemannHypothesis] : ∃ constant : ℝ, ∀ x : ℝ, 1 < x →
      integratedPsi x = x^2/2 - x * Real.log (2 * Real.pi) + constant -
        (∑' i : RiemannXiZerosIndex,
          (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1))).re -
        ∑' k : ℕ, trivialZeroTerm x k := by
  have hξconstants : Summable (fun i : RiemannXiZerosIndex =>
      (1 : ℂ) / (riemannXiZeros i * (riemannXiZeros i + 1))) := by
    simpa only [Complex.ofReal_one, Complex.one_cpow] using (XiHadamardBridge.xi_integrated_zero_sum_bound
      (show (0 : ℝ) < 1 by norm_num)).1
  have htrivialconstants : Summable (fun k : ℕ =>
      (1 : ℂ) / (zeta_trivial_root k * (zeta_trivial_root k + 1))) := by
    have h := spectral_family_inverse zeta_trivial_root trivial_re_lt trivial_ne_zero
      trivial_succ_ne_zero trivial_mass_summable (x := 2) (by norm_num)
    apply ((trivial_terms_summable (x := 2) (by norm_num)).sub h.summable).congr
    intro k
    rw [sub_div]
    ring
  refine ⟨(-zeta_linear_coefficient - 1/2 +
    (∑' i : RiemannXiZerosIndex, 1 / (riemannXiZeros i * (riemannXiZeros i + 1))) +
    (∑' k : ℕ, 1 / (zeta_trivial_root k * (zeta_trivial_root k + 1)))).re, fun x hx => ?_⟩
  have hAbsXi := (XiHadamardBridge.xi_integrated_zero_sum_bound (by linarith : 0 < x)).1
  have hAbsTrivial := trivial_terms_summable hx
  have hz := integrated_hadamard hx
  simp_rw [sub_div] at hz
  rw [hAbsXi.tsum_sub hξconstants, hAbsTrivial.tsum_sub htrivialconstants] at hz
  have hzRe := congrArg Complex.re hz
  have htrivRe : (∑' k : ℕ, (x : ℂ) ^ (zeta_trivial_root k + 1) /
      (zeta_trivial_root k * (zeta_trivial_root k + 1))).re = ∑' k : ℕ, trivialZeroTerm x k := by
    rw [Complex.re_tsum hAbsTrivial]
    exact tsum_congr fun k => by
      rw [show (x : ℂ) ^ (zeta_trivial_root k + 1) / (zeta_trivial_root k * (zeta_trivial_root k + 1)) =
        (trivialZeroTerm x k : ℂ) from trivialZero_complex_term x hx k, Complex.ofReal_re]
  have hre_mul : (zeta_linear_coefficient * ((x - 1 : ℝ) : ℂ)).re =
      zeta_linear_coefficient.re * (x - 1) := by simp [Complex.mul_re]
  have hre_pow : ((x : ℂ)^2).re = x^2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.div_ofNat_re, Complex.one_re, htrivRe, hre_mul, hre_pow,
    zeta_linear_coefficient_re] at hzRe ⊢
  linear_combination hzRe

theorem integrated_psi_bound [GeneralizedRiemannHypothesis] : IntegratedPsiBound := by
  obtain ⟨constant, hformula⟩ := integrated_psi_explicit
  refine ⟨constant, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hzero := (XiHadamardBridge.xi_integrated_zero_sum_bound hx0).2
  have htrivial := trivialZero_absolute_sum x (by linarith)
  have habsTrivial : |∑' k : ℕ, trivialZeroTerm x k| ≤ 1 / (2 * x * (1 - x⁻¹^2)) := by
    have hnorm : Summable (fun k : ℕ => ‖trivialZeroTerm x k‖) := by
      simpa only [Real.norm_eq_abs] using htrivial.1
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hnorm).trans htrivial.2
  have hstrict := IntegratedZetaBounds.elementary_tail_bound hx
  have hpos : 0 ≤ x ^ (3/2 : ℝ) := Real.rpow_nonneg hx0.le _
  unfold integratedError
  rw [hformula x (by linarith)]
  rw [show x^2/2 - x * Real.log (2 * Real.pi) + constant -
    (∑' i : RiemannXiZerosIndex, (x : ℂ) ^ (riemannXiZeros i + 1) /
      (riemannXiZeros i * (riemannXiZeros i + 1))).re - (∑' k : ℕ, trivialZeroTerm x k) -
    (x^2/2 - x * Real.log (2 * Real.pi) + constant) =
    -((∑' i : RiemannXiZerosIndex, (x : ℂ) ^ (riemannXiZeros i + 1) /
      (riemannXiZeros i * (riemannXiZeros i + 1))).re) - (∑' k : ℕ, trivialZeroTerm x k) by ring]
  have htriangle := abs_add_le ((∑' i : RiemannXiZerosIndex,
    (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1))).re)
    (∑' k : ℕ, trivialZeroTerm x k)
  rw [sub_eq_add_neg, ← neg_add, abs_neg]
  have hre := Complex.abs_re_le_norm (∑' i : RiemannXiZerosIndex,
    (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1)))
  linarith

end
end ChenSections.IntegratedZetaPerron
