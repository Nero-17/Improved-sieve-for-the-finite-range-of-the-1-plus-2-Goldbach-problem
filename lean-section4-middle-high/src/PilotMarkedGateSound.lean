import PilotMarkedLabelTable
import OrdinaryGateTable

namespace UnifiedSievePilot

def integerMarkedGate (tested : ℕ → Bool) (label : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, earlier, [] => earlier
  | position, preceding, earlier, prime :: tail =>
    let current := if tested position then max earlier (preceding + 3 * label prime) else earlier
    integerMarkedGate tested label (position + 1) (preceding + label prime) current tail

/-- Replacing labels by outward integer ticks encloses the true strict
forward Rosser maximum, with the same tested positions. -/
theorem integerMarkedGate_encloses (parity : OrdinaryParity) (tested : ℕ → Bool)
    (testMatches : ∀ position, tested position = true ↔ parity.tested position)
    (lower upper : ℕ → ℕ) (label : ℕ → ℝ) (word : List ℕ) :
    (∀ prime ∈ word, (lower prime : ℝ) ≤ label prime ∧ label prime ≤ (upper prime : ℝ)) →
    ∀ (position lowSum highSum lowGate highGate : ℕ) (total previous : ℝ),
      (lowSum : ℝ) ≤ total → total ≤ (highSum : ℝ) →
      (lowGate : ℝ) ≤ previous → previous ≤ (highGate : ℝ) →
      (integerMarkedGate tested lower position lowSum lowGate word : ℝ) ≤
        ordinaryForwardGateMaximum parity label position total previous word ∧
      ordinaryForwardGateMaximum parity label position total previous word ≤
        (integerMarkedGate tested upper position highSum highGate word : ℝ) := by
  induction word with
  | nil =>
    intro bounds position lowSum highSum lowGate highGate total previous
      lowOrdered highOrdered earlierLow earlierHigh
    exact ⟨earlierLow, earlierHigh⟩
  | cons prime tail ih =>
    intro bounds position lowSum highSum lowGate highGate total previous
      lowOrdered highOrdered earlierLow earlierHigh
    have head := bounds prime (by simp)
    have rest (p : ℕ) (member : p ∈ tail) := bounds p (List.mem_cons_of_mem _ member)
    have sumLow : (↑(lowSum + lower prime) : ℝ) ≤ total + label prime := by
      push_cast
      exact add_le_add lowOrdered head.1
    have sumHigh : total + label prime ≤ (↑(highSum + upper prime) : ℝ) := by
      push_cast
      exact add_le_add highOrdered head.2
    by_cases check : parity.tested position
    · have performed := (testMatches position).mpr check
      simp only [integerMarkedGate, ordinaryForwardGateMaximum, check, performed, ite_true]
      apply ih rest _ _ _ _ _ _ _ sumLow sumHigh
      · push_cast [Nat.cast_max]
        exact max_le_max earlierLow (add_le_add lowOrdered
          (mul_le_mul_of_nonneg_left head.1 (by norm_num)))
      · push_cast [Nat.cast_max]
        exact max_le_max earlierHigh (add_le_add highOrdered
          (mul_le_mul_of_nonneg_left head.2 (by norm_num)))
    · have rejected : tested position = false :=
        Bool.eq_false_of_not_eq_true (fun pass => check ((testMatches position).mp pass))
      simpa only [integerMarkedGate, ordinaryForwardGateMaximum, check, rejected,
        Bool.false_eq_true, ite_false] using
        ih rest (position + 1) (lowSum + lower prime) (highSum + upper prime)
          lowGate highGate (total + label prime) previous sumLow sumHigh earlierLow earlierHigh

theorem ordinaryMarkedStrictTest_from_integerGates (parity : OrdinaryParity) (tested : ℕ → Bool)
    (testMatches : ∀ position, tested position = true ↔ parity.tested position)
    (lower upper : ℕ → ℕ) (label : ℕ → ℝ) (word : List ℕ)
    (bounds : ∀ prime ∈ word, (lower prime : ℝ) ≤ label prime ∧ label prime ≤ (upper prime : ℝ))
    {lowerLevel level upperLevel : ℝ} (positive : 0 < level)
    (left : lowerLevel ≤ level) (right : level ≤ upperLevel) :
    ((integerMarkedGate tested upper 1 0 0 word : ℝ) < lowerLevel →
      ordinaryRosserPasses parity label level word) ∧
    (ordinaryRosserPasses parity label level word →
      (integerMarkedGate tested lower 1 0 0 word : ℝ) < upperLevel) := by
  have comparison := integerMarkedGate_encloses parity tested testMatches lower upper label word
    bounds 1 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [ordinaryRosserPasses_iff_forwardGate parity label positive word]
  exact ⟨fun certain => comparison.2.trans_lt (certain.trans_le left),
    fun accepted => (comparison.1.trans_lt accepted).trans_le right⟩

#print axioms integerMarkedGate_encloses
#print axioms ordinaryMarkedStrictTest_from_integerGates

end UnifiedSievePilot
