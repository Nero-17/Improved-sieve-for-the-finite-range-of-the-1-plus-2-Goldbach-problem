import SprintCentralOrdinaryEarlyPrimeCount
import SprintCentralOrdinaryEarlyFrozenRate
import SprintCentralOrdinaryMarkedTriples

namespace UnifiedSievePilot

open Real Finset ChenSections

theorem centralEarly_prime_densityPrice_antitone {first second : ℝ} (positive : 0 < first)
    (ordered : first ≤ second) :
    centralEarlyPrimeDensityPrice second ≤ centralEarlyPrimeDensityPrice first := by
  have secondPositive := positive.trans_le ordered
  have reciprocal : 1 / second ≤ 1 / first := one_div_le_one_div_of_le positive ordered
  have correction : 1 + 1.5 / second ≤ 1 + 1.5 / first :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) positive ordered)
  have priced := mul_le_mul correction reciprocal
    (by positivity : 0 ≤ 1 / second) (by positivity : 0 ≤ 1 + 1.5 / first)
  simpa only [centralEarlyPrimeDensityPrice, div_eq_mul_inv, one_mul] using priced

/-- An actual exterior prime column can use the smaller reciprocal or
whole-prefix count factor, with directed lower inputs to both denominators. -/
theorem centralEarly_prime_column_le [GeneralizedRiemannHypothesis]
    {marks : Finset ℕ} {cutoff endpoint threshold coordinate : ℝ}
    (cutoffLarge : 4500 ≤ cutoff) (endpointPositive : 0 < endpoint)
    (thresholdPositive : 0 < threshold) (thresholdBelow : threshold ≤ log cutoff)
    (coordinateBelow : coordinate ≤ log endpoint)
    (support : ∀ mark ∈ marks, mark.Prime ∧ cutoff < (mark : ℝ) ∧ (mark : ℝ) ≤ endpoint) :
    (marks.card : ℝ) ≤ endpoint *
      min (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold coordinate)) := by
  have densityPositive : 0 < max threshold coordinate :=
    thresholdPositive.trans_le (le_max_left _ _)
  rcases le_or_gt cutoff endpoint with order | before
  · have cutoffNonnegative : 0 ≤ cutoff := by linarith only [cutoffLarge]
    have inclusion : marks ⊆ (Ioc ⌊cutoff⌋₊ ⌊endpoint⌋₊).filter Nat.Prime := by
      intro mark member
      obtain ⟨prime, above, below⟩ := support mark member
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt cutoffNonnegative).mpr above, Nat.le_floor below⟩, prime⟩
    have whole : marks ⊆ (Icc 0 ⌊endpoint⌋₊).filter Nat.Prime := by
      intro mark member
      obtain ⟨prime, _, below⟩ := support mark member
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor below⟩, prime⟩
    have window := (Nat.cast_le.mpr (card_le_card inclusion) :
      (marks.card : ℝ) ≤ ((Ioc ⌊cutoff⌋₊ ⌊endpoint⌋₊).filter Nat.Prime).card).trans
      (centralOrdinary_primeWindow_count_le cutoffLarge order)
    have windowPrice : (marks.card : ℝ) ≤ endpoint * (1 / threshold) := by
      refine window.trans ?_
      simpa only [div_eq_mul_inv, one_mul] using
        div_le_div_of_nonneg_left endpointPositive.le thresholdPositive thresholdBelow
    have endpointLarge : 500 ≤ endpoint := (by norm_num : (500 : ℝ) ≤ 4500).trans (cutoffLarge.trans order)
    have prefixCount := (Nat.cast_le.mpr (card_le_card whole) :
      (marks.card : ℝ) ≤ ((Icc 0 ⌊endpoint⌋₊).filter Nat.Prime).card).trans
      (centralOrdinary_primeCount_from500 endpointLarge)
    have coordinateLower : max threshold coordinate ≤ log endpoint :=
      max_le (thresholdBelow.trans (log_le_log (by linarith only [cutoffLarge]) order)) coordinateBelow
    have prefixPrice : (marks.card : ℝ) ≤ endpoint *
        centralEarlyPrimeDensityPrice (max threshold coordinate) := by
      refine prefixCount.trans ?_
      unfold centralEarlyPrimeDensityPrice at *
      have bound := mul_le_mul_of_nonneg_left (centralEarly_prime_densityPrice_antitone
        densityPositive coordinateLower) endpointPositive.le
      unfold centralEarlyPrimeDensityPrice at bound
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound
    rcases le_total (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold coordinate)) with le | le
    · simpa only [min_eq_left le] using windowPrice
    · simpa only [min_eq_right le] using prefixPrice
  · have empty : marks = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro mark member
      exact (not_lt_of_ge ((support mark member).2.2.trans before.le)) (support mark member).2.1
    rw [empty, card_empty, Nat.cast_zero]
    exact mul_nonneg endpointPositive.le (le_min (by positivity) (by
      unfold centralEarlyPrimeDensityPrice
      positivity))

#print axioms centralEarly_prime_column_le

end UnifiedSievePilot
