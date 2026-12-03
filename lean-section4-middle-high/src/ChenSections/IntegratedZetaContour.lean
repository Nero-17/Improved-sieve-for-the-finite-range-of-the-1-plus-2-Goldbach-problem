import ChenSections.IntegratedZetaSeries
import ChenSections.UpperSupportProofZetaResidues
import ChenSections.UpperSupportProofInputs
import ChenSections.XiHadamardBridge

namespace ChenSections.IntegratedZetaContour

open Complex MeasureTheory
open UpperSupportProof IntegratedZetaPerron

theorem integrated_psi_as_perron {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, zetaPerronIntegrand x (perronLine t)) =
      (integratedPsi x : ℂ) := by
  have hequal (t : ℝ) : zetaPerronIntegrand x (perronLine t) =
      (x : ℂ) ^ (perronLine t + 1) * (-logDeriv riemannZeta (perronLine t)) *
        (1 / (perronLine t * (perronLine t + 1))) := by
    unfold zetaPerronIntegrand
    ring
  simp_rw [hequal]
  exact integrated_mangoldt_perron hx

/-- The exact contour identity yields the error bound used in both sieves. -/
theorem integratedPsiBound_of_contour [GeneralizedRiemannHypothesis]
    (hcontour : ∀ x : ℝ, 18 ≤ x →
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, zetaPerronIntegrand x (perronLine t)) =
        ((x^2/2 - x * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re : ℝ) : ℂ) -
        (∑' i : RiemannXiZerosIndex,
          (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1))) -
        ((∑' k : ℕ, trivialZeroTerm x k : ℝ) : ℂ)) :
    IntegratedPsiBound := by
  refine ⟨(logDeriv riemannZeta (-1)).re, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hsum := XiHadamardBridge.xi_integrated_zero_sum_bound hx0
  have helementary := trivialZero_absolute_sum x (by linarith)
  have hnorm : |∑' k : ℕ, trivialZeroTerm x k| ≤ 1 / (2 * x * (1 - x⁻¹^2)) := by
    have ha : Summable (fun k : ℕ => ‖trivialZeroTerm x k‖) := by
      simpa only [Real.norm_eq_abs] using helementary.1
    exact (by simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm ha).trans helementary.2)
  have hformula := hcontour x hx
  rw [integrated_psi_as_perron hx0] at hformula
  have hremaining : (integratedError (logDeriv riemannZeta (-1)).re x : ℂ) +
        (∑' i : RiemannXiZerosIndex,
          (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1))) =
      -((∑' k : ℕ, trivialZeroTerm x k : ℝ) : ℂ) := by
    unfold integratedError
    rw [Complex.ofReal_sub, hformula]
    ring
  have htail : ‖(integratedError (logDeriv riemannZeta (-1)).re x : ℂ) +
      (∑' i : RiemannXiZerosIndex,
        (x : ℂ) ^ (riemannXiZeros i + 1) / (riemannXiZeros i * (riemannXiZeros i + 1)))‖ ≤
      1 / (2 * x * (1 - x⁻¹^2)) := by
    simpa only [hremaining, norm_neg, Complex.norm_real, Real.norm_eq_abs] using hnorm
  exact (IntegratedZetaBounds.integrated_bound_of_zero_and_tail_bounds hx hsum.2 htail).le

end ChenSections.IntegratedZetaContour
