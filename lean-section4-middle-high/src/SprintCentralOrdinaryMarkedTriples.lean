import SprintCentralOrdinaryPrimeWindow
import SprintTailDistributionSupport
import OrdinaryTerminalPrunedColumns

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical

noncomputable section

private theorem centralOrdinary_markedTriple_gates {length scale : ℝ} {mark first second last : ℕ}
    (scalePositive : 0 < scale) (scaleLe : scale ≤ 1)
    (markPositive : 0 < mark) (firstPositive : 0 < first) (secondPositive : 0 < second)
    (sample : ℕ → ℝ)
    (firstLabel : scale * log (first : ℝ) ≤ ordinaryPhysicalLabel length sample first)
    (secondLabel : scale * log (second : ℝ) ≤ ordinaryPhysicalLabel length sample second)
    (passing : ordinaryRosserPasses .upper (ordinaryPhysicalLabel length sample)
      (ordinaryMarkedLevel length mark) [first, second, last]) :
    (mark : ℝ) ≤ exp (((19 / 40) * length) / scale) / (first : ℝ)^3 ∧
      (mark : ℝ) ≤ exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / scale) /
        ((first : ℝ) * (second : ℝ)) := by
  let label := ordinaryPhysicalLabel length sample
  have passes : ordinaryRosserPassesFrom .upper label (ordinaryMarkedLevel length mark) 1 0 [first, second, last] := passing
  have firstGate : 3 * label first < ordinaryMarkedLevel length mark := by
    simpa only [zero_add] using passes.1 (show OrdinaryParity.upper.tested 1 by norm_num [OrdinaryParity.tested])
  have lastGate : label first + label second + 3 * label last < ordinaryMarkedLevel length mark := by
    have tested : OrdinaryParity.upper.tested (1 + ([first, second] : List ℕ).length) := by norm_num [OrdinaryParity.tested]
    have raw := tail_rosser_gate_at_tested_letter .upper label
      (predecessors := [first, second]) (prime := last) (suffix := []) passes tested
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] using raw
  have markLow : scale * log (mark : ℝ) ≤ log (mark : ℝ) :=
    mul_le_of_le_one_left (log_natCast_nonneg _) scaleLe
  have firstReady : (0 : ℝ) < first := Nat.cast_pos.mpr firstPositive
  have secondReady : (0 : ℝ) < second := Nat.cast_pos.mpr secondPositive
  have markReady : (0 : ℝ) < mark := Nat.cast_pos.mpr markPositive
  unfold ordinaryMarkedLevel ordinaryUnmarkedLevel at firstGate lastGate
  constructor
  · apply (le_div_iff₀ (pow_pos firstReady 3)).mpr
    apply (log_le_iff_le_exp (mul_pos markReady (pow_pos firstReady 3))).mp
    rw [log_mul markReady.ne' (pow_pos firstReady 3).ne', log_pow]
    norm_num only [Nat.cast_ofNat]
    apply (le_div_iff₀ scalePositive).mpr
    change scale * log (first : ℝ) ≤ label first at firstLabel
    nlinarith only [firstGate, firstLabel, markLow]
  · apply (le_div_iff₀ (mul_pos firstReady secondReady)).mpr
    apply (log_le_iff_le_exp (mul_pos markReady (mul_pos firstReady secondReady))).mp
    rw [log_mul markReady.ne' (mul_pos firstReady secondReady).ne', log_mul firstReady.ne' secondReady.ne']
    apply (le_div_iff₀ scalePositive).mpr
    change scale * log (first : ℝ) ≤ label first at firstLabel
    change scale * log (second : ℝ) ≤ label second at secondLabel
    change _ ≤ (19 / 40) * length - 3 * label last
    nlinarith only [lastGate, firstLabel, secondLabel, markLow]

/-- For any fixed retained pair of predecessors and last tested prime,
the actual exterior mark lies in all three manuscript windows. -/
theorem centralOrdinary_markedTriple_count [GeneralizedRiemannHypothesis] {N first second last : ℕ}
    {scale cutoff : ℝ} (scalePositive : 0 < scale) (scaleLe : scale ≤ 1) (cutoffLarge : 4500 ≤ cutoff)
    (firstPositive : 0 < first) (secondPositive : 0 < second) (sample : ℕ → ℝ)
    (firstLabel : scale * log (first : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample first)
    (secondLabel : scale * log (second : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample second) :
    let length := log (N : ℝ)
    let endpoint := min (exp ((21 / 80) * length))
      (min (exp (((19 / 40) * length) / scale) / (first : ℝ)^3)
        (exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / scale) /
          ((first : ℝ) * (second : ℝ))))
    (((ordinaryPrunedLowMarkIndices N).filter (fun mark : ℕ => cutoff < (mark : ℝ) ∧
      ordinaryRosserPasses .upper (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark)
        [first, second, last])).card : ℝ) ≤ endpoint / log cutoff := by
  intro length endpoint
  let marks := (ordinaryPrunedLowMarkIndices N).filter (fun mark : ℕ => cutoff < (mark : ℝ) ∧
    ordinaryRosserPasses .upper (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark)
      [first, second, last])
  have cutoffPositive : 0 < cutoff := by linarith only [cutoffLarge]
  have logPositive : 0 < log cutoff := log_pos (by linarith only [cutoffLarge])
  have endpointNonnegative : 0 ≤ endpoint := by
    unfold endpoint
    exact le_min (exp_pos _).le (le_min (div_nonneg (exp_pos _).le (by positivity))
      (div_nonneg (exp_pos _).le (by positivity)))
  have supporting (mark : ℕ) (member : mark ∈ marks) :
      mark.Prime ∧ cutoff < (mark : ℝ) ∧ (mark : ℝ) ≤ endpoint := by
    obtain ⟨physical, above, passing⟩ := mem_filter.mp member
    obtain ⟨marked, bounded⟩ := mem_filter.mp physical
    have prime := (mem_filter.mp marked).2.1
    have gates := centralOrdinary_markedTriple_gates scalePositive scaleLe prime.pos
      firstPositive secondPositive sample firstLabel secondLabel passing
    exact ⟨prime, above, le_min bounded (le_min gates.1 gates.2)⟩
  rcases le_or_gt cutoff endpoint with ordered | empty
  · have inclusion : marks ⊆ (Ioc ⌊cutoff⌋₊ ⌊endpoint⌋₊).filter Nat.Prime := by
      intro mark member
      obtain ⟨prime, above, bounded⟩ := supporting mark member
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt cutoffPositive.le).mpr above, Nat.le_floor bounded⟩, prime⟩
    exact (Nat.cast_le.mpr (card_le_card inclusion)).trans (centralOrdinary_primeWindow_count_le cutoffLarge ordered)
  have none : marks = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro mark member
    obtain ⟨_, above, bounded⟩ := supporting mark member
    exact (not_lt_of_ge (bounded.trans empty.le)) above
  change (marks.card : ℝ) ≤ _
  rw [none, card_empty, Nat.cast_zero]
  exact div_nonneg endpointNonnegative logPositive.le

#print axioms centralOrdinary_markedTriple_count

end
end UnifiedSievePilot
