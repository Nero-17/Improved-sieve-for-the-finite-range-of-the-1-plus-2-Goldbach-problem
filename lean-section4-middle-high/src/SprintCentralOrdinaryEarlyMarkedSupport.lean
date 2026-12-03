import SprintCentralOrdinaryEarlyPrimeWindow
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset ChenSections

open private centralOrdinary_markedTriple_gates from SprintCentralOrdinaryMarkedTriples

noncomputable section

def centralEarlyMarkedColumn (N larger smaller last : ℕ) (sample : ℕ → ℝ) (cutoff : ℝ) : Finset ℕ := by
  classical
  exact (ordinaryPrunedLowMarkIndices N).filter fun mark =>
    cutoff < (mark : ℝ) ∧ ordinaryRosserPasses .upper (ordinaryPhysicalLabel (log (N : ℝ)) sample)
      (ordinaryMarkedLevel (log (N : ℝ)) mark) [larger, smaller, last]

/-- These are the actual exterior marks in the marked triple, using the
early checked label factor and a lower bound for the last sampled charge. -/
theorem centralEarly_markedColumn_support {N larger smaller last : ℕ}
    {sample : ℕ → ℝ} {cutoff lastCharge : ℝ}
    (largerPositive : 0 < larger) (smallerPositive : 0 < smaller)
    (largerLabel : 0.9963 * log (larger : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample larger)
    (smallerLabel : 0.9963 * log (smaller : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample smaller)
    (lastChargeBelow : lastCharge ≤ 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last / 0.9963)
    {mark : ℕ} (member : mark ∈ centralEarlyMarkedColumn N larger smaller last sample cutoff) :
    mark.Prime ∧ cutoff < (mark : ℝ) ∧ (mark : ℝ) ≤ exp (21 / 80 * log (N : ℝ)) ∧
      (mark : ℝ) ≤ exp ((centralEarlyTestedSlope : ℝ) * log (N : ℝ)) / (larger : ℝ)^3 ∧
      (mark : ℝ) ≤ exp ((centralEarlyTestedSlope : ℝ) * log (N : ℝ) - lastCharge) /
        ((larger : ℝ) * (smaller : ℝ)) := by
  classical
  unfold centralEarlyMarkedColumn at member
  obtain ⟨physical, above, passing⟩ := mem_filter.mp member
  obtain ⟨marked, bounded⟩ := mem_filter.mp physical
  have prime := (mem_filter.mp marked).2.1
  obtain ⟨cube, harmonic⟩ := centralOrdinary_markedTriple_gates (by norm_num : (0 : ℝ) < 0.9963)
    (by norm_num) prime.pos largerPositive smallerPositive sample largerLabel smallerLabel passing
  have cutoffEq : (19 / 40 * log (N : ℝ)) / 0.9963 =
      (centralEarlyTestedSlope : ℝ) * log (N : ℝ) := by
    unfold centralEarlyTestedSlope
    push_cast
    ring
  rw [cutoffEq] at cube
  have harmonicCompare :
      ((19 / 40) * log (N : ℝ) - 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last) / 0.9963 ≤
        (centralEarlyTestedSlope : ℝ) * log (N : ℝ) - lastCharge := by
    rw [sub_div, cutoffEq]
    exact sub_le_sub_left lastChargeBelow _
  exact ⟨prime, above, bounded, cube, harmonic.trans (div_le_div_of_nonneg_right
    (exp_le_exp.mpr harmonicCompare) (by positivity))⟩

#print axioms centralEarly_markedColumn_support

end
end UnifiedSievePilot
