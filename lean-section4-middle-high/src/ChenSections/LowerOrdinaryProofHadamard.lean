import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofHadamardInput
import ChenSections.LowerOrdinaryProofPrincipalZeta

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof Manuscript LowerArithmetic
open scoped Classical
noncomputable section

theorem sharp_principal_quadratic [GeneralizedRiemannHypothesis] (N : ℕ) (hlo : 42.83≤Real.log (N:ℝ)) :
    ‖fullColumn N 1 1 - (N:ℂ)/6‖ ≤ 0.3*Real.sqrt N+1 :=
  sharp_principal_of_integrated IntegratedZetaPerron.integrated_psi_bound N hlo

/-- All actual lower and outer quadratic sums reduce to nonprincipal primitive
characters of conductors whose logarithm is at most 1000. -/
theorem ordinaryPrimeScore_of_nonprincipal_hadamard [GeneralizedRiemannHypothesis] (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hcolumn : ∀ (f : ℕ) [NeZero f], 1<f → Real.log (f:ℝ) ≤ 1000 →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → primitiveHadamardColumnBound N f χ) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N :=
  ordinaryPrimeScore_of_integrated_and_hadamard IntegratedZetaPerron.integrated_psi_bound N he hlo hhi hcolumn

end
end ChenSections.LowerOrdinaryProof
