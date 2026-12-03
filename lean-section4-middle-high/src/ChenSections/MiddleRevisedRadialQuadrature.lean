import ChenSections.MiddleRevisedGateQuadrature
import ChenSections.MiddleRevisedRadialConvexity

open Set

namespace ChenSections.MiddleRevised

/-- The diagonal gate average is bounded by the three radial densities
used in the upper-range switched principal term. -/
theorem longGateDensity_diagonal_average_le_three_nodes {total lower upper : ℝ}
    (totalPos : 0 < total) (lowerPos : 0 < lower) (ordered : lower < upper) :
    (∫ gate in lower..upper, longGateDensity total gate gate) / (upper - lower) ≤
      longGateDensity total lower lower / 4 +
        longGateDensity total ((lower + upper) / 2) ((lower + upper) / 2) / 2 +
        longGateDensity total upper upper / 4 :=
  uniform_gate_average_le_three_nodes (longGateDensity_diagonal_convex totalPos)
    (longGateDensity_diagonal_continuousOn totalPos) lowerPos ordered

#print axioms longGateDensity_diagonal_average_le_three_nodes

end ChenSections.MiddleRevised
