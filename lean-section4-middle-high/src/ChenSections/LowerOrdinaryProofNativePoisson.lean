import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofNativeAssembly
import ChenSections.DirichletPoissonZeroMass

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof Manuscript LowerArithmetic Zeta23.ThmE
noncomputable section

theorem ordinaryPrimeScore_of_integrated_psi [GeneralizedRiemannHypothesis] (hpsi : UpperSupportProof.IntegratedPsiBound)
    (N : ℕ) (he : Even N) (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N := by
  apply ordinaryPrimeScore_of_native_trace hpsi N he hlo hhi
  intro f _ hf χ hp
  simpa only [outerArchimedeanTerm,parity] using DirichletPoissonZeroMass.quadratic_poisson χ hf hp

end
end ChenSections.LowerOrdinaryProof
