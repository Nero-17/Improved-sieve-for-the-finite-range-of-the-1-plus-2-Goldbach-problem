import SprintRosserCells
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

/-- The exact one-prime normalization of the averaged rejection recursion.
The left endpoint normalizes the still untouched finer primes. -/
theorem normalizedRosser_cell_step {left density : ℝ} (leftPositive : 0 < left)
    (densityPositive : 0 < density) (densitySmall : density < 1)
    (previous : ℝ) (response : ℝ → ℝ) :
    ((previous + density * (∫ draw in Icc (0 : ℝ) 1,
      response (rosserCellLabel left density draw))) / (1 - density)) / (left / (1 - density)) =
      previous / left + ∫ label in Icc left (left / (1 - density)), response label / label ^ 2 := by
  have changed := integral_rosserCell_change leftPositive densityPositive densitySmall (1 / left) response
  have normalizedIntegrand : (fun label : ℝ => 1 / left * (left / label ^ 2) * response label) =
      fun label => response label / label ^ 2 := by
    funext label
    rw [rosserCell_last_density leftPositive]
    ring
  rw [normalizedIntegrand, integral_const_mul] at changed
  rw [← changed]
  field_simp [leftPositive.ne', (sub_pos.mpr densitySmall).ne'] <;> ring

/-- In the physical cell the normalized previous rejection response cannot
exceed the continuous response at the larger sampled label. This is the
pointwise lift from the exact one-prime recursion to the continuous one. -/
theorem rosser_cellContinuation_le {left label discrete continuousLeft continuousHere : ℝ}
    (leftPositive : 0 < left) (leftLower : left ≤ label)
    (discreteBound : discrete ≤ left * continuousLeft)
    (continuousNonnegative : 0 ≤ continuousLeft) (continuousOrdered : continuousLeft ≤ continuousHere) :
    discrete / label ^ 2 ≤ continuousHere / label := by
  have labelPositive := leftPositive.trans_le leftLower
  calc
    _ ≤ (left * continuousLeft) / label ^ 2 :=
      div_le_div_of_nonneg_right discreteBound (sq_nonneg _)
    _ ≤ (label * continuousHere) / label ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul leftLower continuousOrdered continuousNonnegative labelPositive.le
    _ = _ := by field_simp [labelPositive.ne']

/-- The comparison is preserved when integrating a tested branch. For an
untested one take `stops` to be false everywhere. -/
theorem rosser_cellIntegral_le {left upper : ℝ} (leftPositive : 0 < left)
    {stops : ℝ → Prop} [DecidablePred stops]
    (discrete continuousAtLeft continuousAtLabel : ℝ → ℝ)
    (discreteBound : ∀ label ∈ Icc left upper,
      discrete label ≤ left * continuousAtLeft label)
    (continuousNonnegative : ∀ label ∈ Icc left upper, 0 ≤ continuousAtLeft label)
    (continuousOrdered : ∀ label ∈ Icc left upper, continuousAtLeft label ≤ continuousAtLabel label)
    (integrableDiscrete : IntegrableOn (fun label =>
      if stops label then 1 / label ^ 2 else discrete label / label ^ 2) (Icc left upper))
    (integrableContinuous : IntegrableOn (fun label =>
      if stops label then 1 / label ^ 2 else continuousAtLabel label / label) (Icc left upper)) :
    (∫ label in Icc left upper, if stops label then 1 / label ^ 2 else discrete label / label ^ 2) ≤
      ∫ label in Icc left upper, if stops label then 1 / label ^ 2 else continuousAtLabel label / label := by
  apply setIntegral_mono_on integrableDiscrete integrableContinuous measurableSet_Icc
  intro label member
  by_cases stop : stops label
  · simp [stop]
  · simp only [stop, ite_false]
    exact rosser_cellContinuation_le leftPositive member.1 (discreteBound label member)
      (continuousNonnegative label member) (continuousOrdered label member)

#print axioms normalizedRosser_cell_step
#print axioms rosser_cellContinuation_le
#print axioms rosser_cellIntegral_le

end

end UnifiedSievePilot
