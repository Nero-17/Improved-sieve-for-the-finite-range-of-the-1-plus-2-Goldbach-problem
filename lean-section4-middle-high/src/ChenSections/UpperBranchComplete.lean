import ChenSections.GRHHypotheses
import ChenSections.UpperBranchMangoldt
import ChenSections.DirichletWindowFormulaMangoldt

namespace ChenSections.UpperBranchComplete

theorem primitive_mangoldt_bounds [GeneralizedRiemannHypothesis] : UpperBranchMangoldt.PrimitiveMangoldtBounds where
  endpoint _ _ χ hq hp _ _ hx hl hc :=
    DirichletWindowFormula.mangoldt_low_conductor_actual χ (by omega) hp hx hl hc
  interval _ _ χ hq hp _ _ hx hl hc :=
    DirichletWindowFormula.mangoldt_general_actual χ (by omega) hp hx hl hc

theorem primitive_prime_bounds [GeneralizedRiemannHypothesis] : UpperBranchSmallConductor.PrimitivePrimeBounds :=
  UpperBranchMangoldt.primitive_prime_bounds primitive_mangoldt_bounds

theorem upper_proposition_of_integrated_psi [GeneralizedRiemannHypothesis] (hpsi : UpperSupportProof.IntegratedPsiBound) :
    Manuscript.UpperProposition :=
  UpperBranchSmallConductor.upper_proposition hpsi primitive_prime_bounds

end ChenSections.UpperBranchComplete
