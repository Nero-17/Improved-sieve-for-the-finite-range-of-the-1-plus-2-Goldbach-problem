import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofNonprincipal
import ChenSections.IntegratedZetaPerronFormula

namespace ChenSections.LowerOrdinaryProof
open LowerArithmetic Manuscript PrimitiveCharacters
open scoped Classical
noncomputable section

theorem principal_full_quadratic_zeta [GeneralizedRiemannHypothesis] (N : ℕ) (hlo : 42.83 ≤ Real.log (N : ℝ))
    (χ : DirichletCharacter ℂ 1) :
    ‖fullColumn N 1 χ - (N : ℂ)/6‖ ≤ Real.sqrt N * (-1/16+0.6) + 2 := by
  exact principal_full_quadratic IntegratedZetaPerron.integrated_psi_bound N
    (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hlo)) hlo χ

theorem ordinaryPrimeScore_of_nonprincipal_estimates [GeneralizedRiemannHypothesis] (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hLower : nonprincipalLowerEstimate N) (hOuter : outerPrimitiveEstimates N) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N :=
  ordinaryPrimeScore_of_quadratic_estimates N he hlo hhi
    (lowerPrimitiveEstimate_of_nonprincipal IntegratedZetaPerron.integrated_psi_bound N hlo hLower) hOuter

end
end ChenSections.LowerOrdinaryProof
