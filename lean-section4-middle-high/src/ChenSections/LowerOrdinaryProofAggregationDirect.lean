import ChenSections.LowerOrdinaryProofAggregation
import ChenSections.LowerOrdinaryProofExplicit
import ChenSections.LowerRowProofDirect

/-! The ordinary score with the finite prime-column certificates and
all tail and endpoint charges discharged. -/

namespace ChenSections.LowerOrdinaryProof
open LowerArithmetic LowerRowProof Manuscript PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

theorem ordinary_score_of_local_estimates {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hexplicit : ∀ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset,
      ∀ χ ∈ primitiveFamily (headLevel S),
        ‖fullColumn N (headLevel S) χ - (if S = ∅ then (N : ℂ)/6 else 0)‖ ≤
          Real.sqrt N * ((50/193)*Real.log (headLevel S) - 1/16 + (if S = ∅ then 0.6 else 0)) + 2)
    (hfirst : ∀ p ∈ firstIndices N, siftedProgression N p ≤
      (((N : ℝ)/6)*lowerProduct N)*rowChargeAt firstRows p + 15*(Real.log N/4))
    (hsq : ∀ p ∈ squareIndices N, siftedProgression N (p*p) ≤
      (((N : ℝ)/6)*lowerProduct N)*rowChargeAt squareRows p + Real.log N/4 +
      if (p : ℝ) ≤ mediumCutoff then 15*(Real.log N/4) else 0) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N :=
  ordinary_score_of_individual_rows hN he hlo hhi
    (lower_sieve_of_full_quadratic_explicit_formula N hN hlo hhi hexplicit) hfirst hsq prime_columns_unconditional

end
end ChenSections.LowerOrdinaryProof
