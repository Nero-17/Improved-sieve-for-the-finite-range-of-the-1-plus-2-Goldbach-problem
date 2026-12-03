import SprintSecantRow086Prices
import SprintSecantOrdinaryAPClosed
import SprintSecantSwitchedSpectrumVerifiedRow

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual sieve gap and representation on the first secant row. -/
theorem sprintSecantRow086 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : 65 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 131 / 2) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have rightDecimal : log (N : ℝ) ≤ 65.5 := by convert right using 1 <;> norm_num
  exact sprintSecantRow086_of_certificates even left right
    (ordinarySecant_signedAP_010675_GRH even left right)
    (sprintSecantSwitchedSpectrum_row positive left rightDecimal)

#print axioms sprintSecantRow086

end UnifiedSievePilot
