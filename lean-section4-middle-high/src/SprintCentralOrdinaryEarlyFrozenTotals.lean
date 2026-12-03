import SprintCentralOrdinaryEarlyFrozenCheck01
import SprintCentralOrdinaryEarlyFrozenCheck02
import SprintCentralOrdinaryEarlyFrozenCheck03
import SprintCentralOrdinaryEarlyFrozenCheck04
import SprintCentralOrdinaryEarlyFrozenCheck05
import SprintCentralOrdinaryEarlyFrozenCheck06
import SprintCentralOrdinaryEarlyFrozenCheck07
import SprintCentralOrdinaryEarlyFrozenCheck08
import SprintCentralOrdinaryEarlyFrozenCheck09
import SprintCentralOrdinaryEarlyFrozenCheck10

namespace UnifiedSievePilot

/-- Certified early former-pair, crossing-pair, and new-pair coefficients
over the exact fifty eligible last primes. -/
theorem centralEarlyFrozenTotals :
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256 ∧
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185 ∧
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007 := by
  have ready : centralEarlyFrozenRows.all centralEarlyCachedRowCheck = true := by
    simp only [centralEarlyFrozenRows, List.all_append, centralEarlyFrozenFirstBand_checked,
      centralEarlyFrozenSecondBand_checked, centralEarlyFrozenThirdBand_checked,
      centralEarlyFrozenFourthBand_checked, centralEarlyFrozenFifthBand_checked,
      centralEarlyFrozenSixthBand_checked, centralEarlyFrozenSeventhBand_checked,
      centralEarlyFrozenEighthBand_checked, centralEarlyFrozenNinthBand_checked,
      centralEarlyFrozenTenthBand_checked, Bool.and_true]
  exact centralEarlyFrozenTotals_of_inequalities
    (fun row member => centralEarlyCachedRowCheck_sound (List.all_eq_true.mp ready row member))

#print axioms centralEarlyFrozenTotals

end UnifiedSievePilot
