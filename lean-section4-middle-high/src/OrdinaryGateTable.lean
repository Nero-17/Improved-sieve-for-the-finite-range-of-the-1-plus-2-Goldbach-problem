import OrdinaryRosser

namespace UnifiedSievePilot

noncomputable section

/-- Maximum of the actual ordered tests on one word. The zero for the empty
list is the baseline recorded by the certificate table. -/
def ordinaryGateMaximum (parity : OrdinaryParity) (label : ℕ → ℝ) :
    ℕ → ℝ → List ℕ → ℝ
  | _, _, [] => 0
  | position, preceding, p :: tail => by
      classical
      let later := ordinaryGateMaximum parity label (position + 1) (preceding + label p) tail
      exact if parity.tested position then max (preceding + 3 * label p) later else later

theorem ordinaryRosserPassesFrom_iff_gateMaximum (parity : OrdinaryParity)
    (label : ℕ → ℝ) {level : ℝ} (positive : 0 < level) (word : List ℕ) :
    ∀ position preceding, ordinaryRosserPassesFrom parity label level position preceding word ↔
      ordinaryGateMaximum parity label position preceding word < level := by
  induction word with
  | nil => intro position preceding; simp [ordinaryRosserPassesFrom, ordinaryGateMaximum, positive]
  | cons p tail ih =>
    intro position preceding
    by_cases tested : parity.tested position
    · simp only [ordinaryRosserPassesFrom, ordinaryGateMaximum, tested, true_implies, if_pos,
        max_lt_iff, ih]
    · simp only [ordinaryRosserPassesFrom, ordinaryGateMaximum, tested, false_implies, if_false,
        true_and, ih]

/-- A forward pass computes the same maximum as the sieve predicate. It keeps
the earlier maximum when the current position is untested. -/
def ordinaryForwardGateMaximum (parity : OrdinaryParity) (label : ℕ → ℝ) :
    ℕ → ℝ → ℝ → List ℕ → ℝ
  | _, _, earlier, [] => earlier
  | position, preceding, earlier, p :: tail => by
      classical
      let current := if parity.tested position then max earlier (preceding + 3 * label p) else earlier
      exact ordinaryForwardGateMaximum parity label (position + 1) (preceding + label p) current tail

theorem ordinaryForwardGateMaximum_eq (parity : OrdinaryParity) (label : ℕ → ℝ)
    (word : List ℕ) : ∀ position preceding earlier, 0 ≤ earlier →
      ordinaryForwardGateMaximum parity label position preceding earlier word =
        max earlier (ordinaryGateMaximum parity label position preceding word) := by
  induction word with
  | nil =>
    intro position preceding earlier nonnegative
    simp [ordinaryForwardGateMaximum, ordinaryGateMaximum, max_eq_left nonnegative]
  | cons p tail ih =>
    intro position preceding earlier nonnegative
    by_cases tested : parity.tested position
    · simp only [ordinaryForwardGateMaximum, ordinaryGateMaximum, tested, if_pos]
      rw [ih _ _ _ (nonnegative.trans (le_max_left _ _)), max_assoc]
    · simp only [ordinaryForwardGateMaximum, ordinaryGateMaximum, tested, if_neg]
      exact ih _ _ _ nonnegative

theorem ordinaryRosserPasses_iff_forwardGate (parity : OrdinaryParity) (label : ℕ → ℝ)
    {level : ℝ} (positive : 0 < level) (word : List ℕ) :
    ordinaryRosserPasses parity label level word ↔ ordinaryForwardGateMaximum parity label 1 0 0 word < level := by
  unfold ordinaryRosserPasses
  rw [ordinaryForwardGateMaximum_eq _ _ _ _ _ _ le_rfl, max_lt_iff, and_iff_right positive]
  exact ordinaryRosserPassesFrom_iff_gateMaximum parity label positive word 1 0

#print axioms ordinaryRosserPasses_iff_forwardGate

end

end UnifiedSievePilot
