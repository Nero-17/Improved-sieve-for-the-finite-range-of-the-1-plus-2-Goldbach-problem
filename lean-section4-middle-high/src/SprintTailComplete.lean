import SprintGlobal
import SprintTailSwitchedPrincipalPrice
import SprintTailSwitchedSmoothedBudget

namespace UnifiedSievePilot

open Real ChenSections

set_option maxRecDepth 4096

/-- Add the actual ordinary and switched scores, including the four-in-a-
hundred-million collision allowance from smoothing at the actual radius. -/
theorem sprintTail_margin_of_previous_high_band {N : ℕ} {distributionError : ℝ}
    (tail : 280 ≤ log (N : ℝ))
    (ordinary : (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N)
    (weightedError : log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * distributionError ≤ 1.114)
    (switched : actualSwitchedScore N ≤
      (sprintTailPreviousSwitch (log (N : ℝ)) + 0.00000004) * sieveScale N) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have margin : (3 / 10000 : ℝ) < 0.1992602454 - distributionError -
      (sprintTailPreviousSwitch (log (N : ℝ)) + 0.00000004) := by
    linarith only [sprintTailPreviousHighBand_margin_normalized_relaxed tail weightedError]
  calc
    _ < (0.1992602454 - distributionError -
        (sprintTailPreviousSwitch (log (N : ℝ)) + 0.00000004)) * sieveScale N :=
      mul_lt_mul_of_pos_right margin (sieveScale_pos positive)
    _ ≤ _ := by rw [sub_mul]; exact sub_le_sub ordinary switched

/-- Interval assembly with the two remaining analytic inputs exposed. The
ordinary input concerns the actual marks and the weighted distribution fee. -/
theorem sprintTail_range_margin_of_ordinary_and_raw [GeneralizedRiemannHypothesis]
    (ordinary : ∀ N : ℕ, Even N → 280 ≤ log (N : ℝ) → log (N : ℝ) ≤ 4600 →
      ∃ distributionError : ℝ,
        (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N ∧
        log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * distributionError ≤ 1.114)
    (rawBound : ∀ length : ℝ, 280 ≤ length → length ≤ 4600 →
      sprintTailSwitchedRawWide length ≤ 0.27629 - 1.345 / length) :
    SprintRangeMargin 280 4600 := by
  intro N even tail endBound
  obtain ⟨distributionError, ordinaryScore, weightedError⟩ := ordinary N even tail endBound
  exact sprintTail_margin_of_previous_high_band tail ordinaryScore weightedError
    (sprintTailSwitched_actual_le_of_legacyPrincipal tail
      (sprintTailSwitched_legacyPrincipal_le_price_of_raw tail (rawBound _ tail endBound)))

#print axioms sprintTail_margin_of_previous_high_band
#print axioms sprintTail_range_margin_of_ordinary_and_raw

end UnifiedSievePilot
