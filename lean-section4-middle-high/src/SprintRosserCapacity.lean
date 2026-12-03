import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Rejection mass after admitting at most the stated number of labels.
The integration variable is the largest remaining label. -/
def rosserTruncatedMass : ℕ → Bool → ℝ → ℝ → ℝ≥0∞
  | 0, _, _, _ => 0
  | depth + 1, startsTested, capacity, top =>
      ∫⁻ label in Icc (1 : ℝ) top,
        if startsTested then
          if capacity ≤ 3 * label then ENNReal.ofReal (1 / label ^ 2)
          else ENNReal.ofReal (1 / label) * rosserTruncatedMass depth false (capacity - label) label
        else ENNReal.ofReal (1 / label) * rosserTruncatedMass depth true (capacity - label) label

/-- When a formerly failed test now passes, the next failure is an even
continuation at relative capacity above two. Its normalized classical bound
caps its charge by the former terminal payment, at every truncation depth. -/
theorem rosserTruncatedMass_antitone_capacity
    (evenContinuation : ∀ depth (capacity top : ℝ), 1 ≤ top → 2 * top < capacity →
      rosserTruncatedMass depth false capacity top ≤ ENNReal.ofReal (1 / top))
    (depth : ℕ) (startsTested : Bool) (top : ℝ) :
    Antitone (fun capacity => rosserTruncatedMass depth startsTested capacity top) := by
  induction depth generalizing startsTested top with
  | zero => simp [Antitone, rosserTruncatedMass]
  | succ depth ih =>
    intro lowerCapacity upperCapacity capacitiesOrdered
    cases startsTested
    · simp only [rosserTruncatedMass, Bool.false_eq_true, if_false]
      apply lintegral_mono
      intro label
      exact mul_le_mul_of_nonneg_left (ih true label (sub_le_sub_right capacitiesOrdered label)) zero_le
    · simp only [rosserTruncatedMass, if_true]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with label inRange
      by_cases lowerStops : lowerCapacity ≤ 3 * label
      · by_cases upperStops : upperCapacity ≤ 3 * label
        · simp [lowerStops, upperStops]
        · simp only [lowerStops, upperStops, if_true, if_false]
          have labelPositive : 0 < label := zero_lt_one.trans_le inRange.1
          have continuationBound := evenContinuation depth (upperCapacity - label) label inRange.1
            (by linarith only [lt_of_not_ge upperStops])
          apply (mul_le_mul_of_nonneg_left continuationBound zero_le).trans_eq
          rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one labelPositive.le)]
          congr 1
          field_simp [labelPositive.ne'] <;> ring
      · have upperPasses : ¬ upperCapacity ≤ 3 * label := by
          exact fun upperStops => lowerStops (capacitiesOrdered.trans upperStops)
        simp only [lowerStops, upperPasses, if_false]
        exact mul_le_mul_of_nonneg_left (ih false label (sub_le_sub_right capacitiesOrdered label)) zero_le

def rosserRecursiveMass (startsTested : Bool) (capacity top : ℝ) : ℝ≥0∞ :=
  ⨆ depth, rosserTruncatedMass depth startsTested capacity top

theorem rosserTruncatedMass_mono_top (depth : ℕ) (startsTested : Bool) (capacity : ℝ) :
    Monotone (rosserTruncatedMass depth startsTested capacity) := by
  intro lower upper ordered
  cases depth
  · rfl
  · simp only [rosserTruncatedMass]
    exact lintegral_mono_set (fun _ membership => ⟨membership.1, membership.2.trans ordered⟩)

theorem rosserTruncatedMass_mono_depth (startsTested : Bool) (capacity top : ℝ) :
    Monotone (fun depth => rosserTruncatedMass depth startsTested capacity top) := by
  apply monotone_nat_of_le_succ
  intro depth
  induction depth generalizing startsTested capacity top with
  | zero => exact bot_le
  | succ depth ih =>
    simp only [rosserTruncatedMass]
    apply lintegral_mono
    intro label
    cases startsTested
    · change ENNReal.ofReal (1 / label) * rosserTruncatedMass depth true (capacity - label) label ≤
        ENNReal.ofReal (1 / label) * rosserTruncatedMass (depth + 1) true (capacity - label) label
      exact mul_le_mul_of_nonneg_left (ih true (capacity - label) label) zero_le
    · by_cases stops : capacity ≤ 3 * label
      · simp [stops]
      · simp only [stops, ite_false, ite_true]
        change ENNReal.ofReal (1 / label) * rosserTruncatedMass depth false (capacity - label) label ≤
          ENNReal.ofReal (1 / label) * rosserTruncatedMass (depth + 1) false (capacity - label) label
        exact mul_le_mul_of_nonneg_left (ih false (capacity - label) label) zero_le

theorem rosserTruncatedMass_eq_of_nonpos (depth : ℕ) (startsTested : Bool) {first second : ℝ}
    (firstNonpositive : first ≤ 0) (secondNonpositive : second ≤ 0) (top : ℝ) :
    rosserTruncatedMass depth startsTested first top =
      rosserTruncatedMass depth startsTested second top := by
  induction depth generalizing startsTested first second top with
  | zero => rfl
  | succ depth ih =>
    simp only [rosserTruncatedMass]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with label inRange
    cases startsTested
    · have firstResidual : first - label ≤ 0 := by linarith only [firstNonpositive, inRange.1]
      have secondResidual : second - label ≤ 0 := by linarith only [secondNonpositive, inRange.1]
      simp [ih true firstResidual secondResidual label]
    · have firstStops : first ≤ 3 * label := by linarith only [firstNonpositive, inRange.1]
      have secondStops : second ≤ 3 * label := by linarith only [secondNonpositive, inRange.1]
      simp [firstStops, secondStops]

/-- A uniform bound for the full limiting measure follows from the two
recursive states alone. Each continuation is bounded by the mass at its
largest remaining label divided by that label. -/
theorem rosserTruncatedMass_le_top (depth : ℕ) (startsTested : Bool) (capacity : ℝ) {top : ℝ}
    (topLower : 1 ≤ top) :
    rosserTruncatedMass depth startsTested capacity top ≤ ENNReal.ofReal top := by
  induction depth generalizing startsTested capacity top with
  | zero => exact bot_le
  | succ depth ih =>
    have continuation (nextTested : Bool) {label : ℝ} (labelLower : 1 ≤ label) :
        ENNReal.ofReal (1 / label) * rosserTruncatedMass depth nextTested (capacity - label) label ≤ 1 := by
      have labelPositive : 0 < label := zero_lt_one.trans_le labelLower
      apply (mul_le_mul_of_nonneg_left (ih nextTested (capacity - label) labelLower) zero_le).trans_eq
      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one labelPositive.le),
        div_mul_cancel₀ _ labelPositive.ne', ENNReal.ofReal_one]
    have terminal {label : ℝ} (labelLower : 1 ≤ label) : ENNReal.ofReal (1 / label ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_one (pow_pos (zero_lt_one.trans_le labelLower) _)).mpr
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) labelLower 2
    simp only [rosserTruncatedMass]
    apply le_trans ?_ (show (∫⁻ _label in Icc (1 : ℝ) top, (1 : ℝ≥0∞)) ≤ ENNReal.ofReal top by
      simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      linarith)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with label inRange
    cases startsTested
    · simpa using continuation true inRange.1
    · by_cases stops : capacity ≤ 3 * label
      · simpa [stops] using terminal inRange.1
      · simpa [stops] using continuation false inRange.1

theorem rosserRecursiveMass_finite (startsTested : Bool) (capacity : ℝ) {top : ℝ}
    (topLower : 1 ≤ top) : rosserRecursiveMass startsTested capacity top < ⊤ :=
  (iSup_le fun depth => rosserTruncatedMass_le_top depth startsTested capacity topLower).trans_lt
    ENNReal.ofReal_lt_top

theorem rosserRecursiveMass_antitone_capacity
    (evenContinuation : ∀ depth (capacity top : ℝ), 1 ≤ top → 2 * top < capacity →
      rosserTruncatedMass depth false capacity top ≤ ENNReal.ofReal (1 / top))
    (startsTested : Bool) (top : ℝ) :
    Antitone (fun capacity => rosserRecursiveMass startsTested capacity top) := by
  intro lowerCapacity upperCapacity ordered
  exact iSup_mono fun depth =>
    rosserTruncatedMass_antitone_capacity evenContinuation depth startsTested top ordered

#print axioms rosserTruncatedMass_antitone_capacity
#print axioms rosserTruncatedMass_mono_top
#print axioms rosserTruncatedMass_mono_depth
#print axioms rosserTruncatedMass_eq_of_nonpos
#print axioms rosserRecursiveMass_finite
#print axioms rosserRecursiveMass_antitone_capacity

end

end UnifiedSievePilot
