import RSBounds.PsiFinite.SmallRange
import RSBounds.PsiFinite.Campaign.T1.Asm.G0
import RSBounds.PsiFinite.Campaign.T1.Asm.G1
import RSBounds.PsiFinite.Campaign.T1.Asm.G2
import RSBounds.PsiFinite.Campaign.T1.Asm.G3ToOneBillion
import PilotThetaRangeTransfer

namespace PsiFinite

private theorem boundOnToOneBillion : BoundOn 4 5 10000 1000220432 := by
  have step := Campaign.T1.grp0.comp
    (Campaign.T1.grp1.comp (Campaign.T1.grp2.comp Campaign.T1.grp3_to_one_billion))
  exact (step encl_tenK).2

/-- The certified finite error used for the pilot, with the last verified interval trimmed to its cutoff. -/
theorem psi_abs_sub_le_four_fifths_sqrt_to_one_billion {x : ℝ} (lower : 1500 ≤ x)
    (upper : x ≤ 10^9) : |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  by_cases small : x < 10000
  · exact small_four_fifths lower small
  · have bound := boundOnToOneBillion x (by norm_num; linarith) (by norm_num at upper ⊢; linarith)
    simpa using bound

theorem psi_abs_sub_le_sqrt_to_one_billion {x : ℝ} (lower : 8 < x) (upper : x ≤ 10^9) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x := by
  by_cases small : x < 1500
  · exact small_sqrt lower.le (by linarith)
  · exact (psi_abs_sub_le_four_fifths_sqrt_to_one_billion (le_of_not_gt small) upper).trans
      (by linarith only [Real.sqrt_nonneg x])

end PsiFinite

namespace ChenSections.MiddleRevised

/-- The signed finite θ bound for the lower portion of the pilot's long-prime range. -/
theorem pilot_theta_signed_to_one_billion {x : ℝ} (lower : 2500000 ≤ x) (upper : x ≤ 10^9) :
    0 ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.95 * Real.sqrt x :=
  theta_signed_of_psi_to_one_billion lower upper
    (fun _ lower upper => PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion lower upper)
    (fun _ lower upper => PsiFinite.psi_abs_sub_le_sqrt_to_one_billion lower upper)

/-- Apply the explicit analytic ψ estimate above the finite cutoff with certified prime powers. -/
theorem pilot_theta_high_to_one_trillion_of_psi
    (psiExplicit : ∀ x : ℝ, 10^9 ≤ x →
      |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) - 0.2985 * Real.log x + 4.64))
    (x : ℝ) (lower : 10^9 ≤ x) (upper : x ≤ 10^12) :
    |Chebyshev.theta x - x| ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) :=
  theta_sharp_high_to_one_trillion lower upper (psiExplicit x lower) (fun y yLower yUpper =>
    by
      have psiUpper := (abs_le.mp (PsiFinite.psi_abs_sub_le_sqrt_to_one_billion
        (x := y) (by linarith) (by norm_num at yUpper ⊢; linarith))).2
      linarith only [psiUpper])

#print axioms PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
#print axioms pilot_theta_signed_to_one_billion
#print axioms pilot_theta_high_to_one_trillion_of_psi

end ChenSections.MiddleRevised
