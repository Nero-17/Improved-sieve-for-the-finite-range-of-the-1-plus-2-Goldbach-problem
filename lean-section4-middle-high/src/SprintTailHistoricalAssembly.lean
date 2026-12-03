import SprintTailComplete
import SprintTailRadialCompatibility
import SprintTailHistoricalRadial

namespace UnifiedSievePilot

open Real ChenSections ChenSections.SectionFour

set_option linter.concreteInstances false

/-- The proved historical analytic bound applies to exactly the wide radial
quantity obtained from the current physical switched square. -/
theorem sprintTailSwitched_rawWide_le [GeneralizedRiemannHypothesis] {length : ℝ}
    (tail : 280 ≤ length) : sprintTailSwitchedRawWide length ≤ 0.27629 - 1.345 / length := by
  rw [sprintTailSwitchedRawWide_eq_historical]
  exact upperSwitchWideRampedPrincipal_late_le tail

/-- The physical switched bound across the entire late range, including
the finite reserve for smoothing at the current moving radius. -/
theorem sprintTailSwitched_actual_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    actualSwitchedScore N ≤ (sprintTailPreviousSwitch (log (N : ℝ)) + 0.00000004) * sieveScale N :=
  sprintTailSwitched_actual_le_of_legacyPrincipal tail
    (sprintTailSwitched_legacyPrincipal_le_price_of_raw tail (sprintTailSwitched_rawWide_le tail))

/-- Close the late score margin once its actual ordinary bound is supplied. -/
theorem sprintTail_range_margin_of_ordinary [GeneralizedRiemannHypothesis]
    (ordinary : ∀ N : ℕ, Even N → 280 ≤ log (N : ℝ) → log (N : ℝ) ≤ 4600 →
      ∃ distributionError : ℝ,
        (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N ∧
        log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * distributionError ≤ 1.114) :
    SprintRangeMargin 280 4600 :=
  sprintTail_range_margin_of_ordinary_and_raw ordinary (fun _ tail _ => sprintTailSwitched_rawWide_le tail)

#print axioms sprintTailSwitched_rawWide_le
#print axioms sprintTailSwitched_actual_le
#print axioms sprintTail_range_margin_of_ordinary

end UnifiedSievePilot
