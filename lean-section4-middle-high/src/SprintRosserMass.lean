import SprintRosserCapacity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Joint measurability in the residual capacity and the top label. -/
theorem measurable_rosserTruncatedMass (depth : ℕ) (startsTested : Bool) :
    Measurable (fun p : ℝ × ℝ => rosserTruncatedMass depth startsTested p.1 p.2) := by
  induction depth generalizing startsTested with
  | zero => exact measurable_const
  | succ depth ih =>
    classical
    let charge (p : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
      if startsTested then
        if p.1.1 ≤ 3 * p.2 then ENNReal.ofReal (1 / p.2 ^ 2)
        else ENNReal.ofReal (1 / p.2) * rosserTruncatedMass depth false (p.1.1 - p.2) p.2
      else ENNReal.ofReal (1 / p.2) * rosserTruncatedMass depth true (p.1.1 - p.2) p.2
    let inRange : Set ((ℝ × ℝ) × ℝ) := {p | p.2 ∈ Icc 1 p.1.2}
    have measResidual : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1 - p.2, p.2)) := by fun_prop
    have measContinuation (phase : Bool) : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (1 / p.2) * rosserTruncatedMass depth phase (p.1.1 - p.2) p.2) :=
      (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (1 / p.2))).mul
        ((ih phase).comp measResidual)
    have measCharge : Measurable charge := by
      cases startsTested
      · exact measContinuation true
      · change Measurable (fun p : (ℝ × ℝ) × ℝ =>
          if p.1.1 ≤ 3 * p.2 then ENNReal.ofReal (1 / p.2 ^ 2)
          else ENNReal.ofReal (1 / p.2) * rosserTruncatedMass depth false (p.1.1 - p.2) p.2)
        refine Measurable.ite ?_ ?_ (measContinuation false)
        · exact measurableSet_le measurable_fst.fst (measurable_snd.const_mul 3)
        · fun_prop
    have measRange : MeasurableSet inRange := by
      change MeasurableSet ({p : (ℝ × ℝ) × ℝ | 1 ≤ p.2} ∩ {p | p.2 ≤ p.1.2})
      exact (measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop))
    have toJoint := (measCharge.indicator measRange).lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert toJoint using 1
    funext p
    rw [rosserTruncatedMass, ← lintegral_indicator measurableSet_Icc]
    rfl

theorem measurable_rosserRecursiveMass (startsTested : Bool) :
    Measurable (fun p : ℝ × ℝ => rosserRecursiveMass startsTested p.1 p.2) := by
  exact Measurable.iSup (fun depth : ℕ => measurable_rosserTruncatedMass depth startsTested)

theorem rosserRecursiveMass_monotone_top (startsTested : Bool) (capacity : ℝ) :
    Monotone (rosserRecursiveMass startsTested capacity) := by
  intro lower upper ordered
  exact iSup_mono (fun depth => rosserTruncatedMass_mono_top depth startsTested capacity ordered)

theorem rosserRecursiveMass_clamp (startsTested : Bool) (capacity top : ℝ) :
    rosserRecursiveMass startsTested capacity top = rosserRecursiveMass startsTested (max 0 capacity) top := by
  by_cases nonnegative : 0 ≤ capacity
  · rw [max_eq_right nonnegative]
  · rw [max_eq_left (le_of_not_ge nonnegative)]
    unfold rosserRecursiveMass
    exact iSup_congr (fun depth => rosserTruncatedMass_eq_of_nonpos depth startsTested
      (le_of_not_ge nonnegative) le_rfl top)

#print axioms measurable_rosserTruncatedMass
#print axioms measurable_rosserRecursiveMass
#print axioms rosserRecursiveMass_monotone_top
#print axioms rosserRecursiveMass_clamp

end

end UnifiedSievePilot
