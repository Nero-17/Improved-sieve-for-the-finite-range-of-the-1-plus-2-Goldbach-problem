import SprintTailBaseRestoration
import SprintTailBaseHighProjection
import SprintTailBaseVolumeMertens

namespace UnifiedSievePilot

open Real ChenSections
open scoped BigOperators

noncomputable section

/-- The restoration and repeated-square expense of the actual ordinary score. -/
theorem sprintTailBase_restoration_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (bases : Finset ℕ) (basesCard : bases.card ≤ 512) (lengthLower : 280 ≤ log (N : ℝ)) :
    sprintTailOrdinaryRestoration N bases ≤ 0.000010 * sieveScale N :=
  sprintTailBase_restoration_le bases basesCard lengthLower
    (sprintTailBase_volumeLowerMertens_GRH lengthLower)

/-- The ordinary normalized floor from the physical low Rosser net, the
individual high Selberg columns, and the weighted Abel bound. -/
theorem sprintTailOrdinaryBase_of_actual_components_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (bases coordinates : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime) (basesCard : bases.card ≤ 512)
    (lengthLower : 280 ≤ log (N : ℝ)) {distributionError : ℝ}
    (lowNet : (0.4065696748 - distributionError - sprintTailOrdinaryLowAbel (log (N : ℝ))) * sieveScale N ≤
      sprintTailOrdinaryLowNet N bases coordinates)
    (selberg : ∀ q ∈ ordinaryPrunedHighMarkIndices N,
      ordinaryPrunedSievedColumn N q bases ≤
        (2 * exp eulerMascheroniConstant * (3 / 32) /
          (((q : ℝ) - 1) * (0.4838 - log (q : ℝ) / log (N : ℝ)))) * sieveScale N)
    (weightedReciprocals : (1.78108 * (3 / 32)) *
      (∑ q ∈ ordinaryPrunedHighMarkIndices N, sprintTailHighMarkKernel (log (N : ℝ)) q) ≤
      sprintTailHighMarkPrincipal + sprintTailOrdinaryHighAbel (log (N : ℝ))) :
    (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N :=
  sprintTailOrdinaryBase_of_volume bases coordinates lengthLower primeBases basesCard
    (sprintTailBase_volumeLowerMertens_GRH lengthLower) lowNet
    (sprintTailBase_highMark_of_columns bases lengthLower selberg weightedReciprocals)

#print axioms sprintTailBase_restoration_GRH
#print axioms sprintTailOrdinaryBase_of_actual_components_GRH

end

end UnifiedSievePilot
