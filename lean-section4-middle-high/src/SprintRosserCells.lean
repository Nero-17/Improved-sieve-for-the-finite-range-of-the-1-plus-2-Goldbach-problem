import OrdinaryRosser
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

def rosserCellLabel (left density draw : ℝ) : ℝ := left / (1 - density * draw)

def rosserCellDraw (left density label : ℝ) : ℝ := (1 - left / label) / density

private theorem inverseCell_derivative {left density label : ℝ}
    (densityPositive : 0 < density) (labelPositive : 0 < label) :
    HasDerivAt (rosserCellDraw left density) (left / (density * label ^ 2)) label := by
  have derivative := ((hasDerivAt_const label (1 : ℝ)).sub
    ((hasDerivAt_const label left).div (hasDerivAt_id label) labelPositive.ne')).div_const density
  convert derivative using 1 <;> first | rfl |
    (dsimp; field_simp [densityPositive.ne', labelPositive.ne'] <;> ring)

private theorem draw_maps_cell {left density : ℝ}
    (leftPositive : 0 < left) (densityPositive : 0 < density) (densitySmall : density < 1) :
    MapsTo (rosserCellDraw left density) (Icc left (left / (1 - density))) (Icc 0 1) := by
  intro label member
  have labelPositive : 0 < label := leftPositive.trans_le member.1
  have lower : left / label ≤ 1 := (div_le_iff₀ labelPositive).mpr (by simpa using member.1)
  have upper : 1 - density ≤ left / label := by
    apply (le_div_iff₀ labelPositive).mpr
    simpa only [mul_comm] using (le_div_iff₀ (sub_pos.mpr densitySmall)).mp member.2
  exact ⟨div_nonneg (sub_nonneg.mpr lower) densityPositive.le,
    (div_le_iff₀ densityPositive).mpr (by linarith only [upper])⟩

private theorem label_maps_draw {left density : ℝ}
    (leftPositive : 0 < left) (densityPositive : 0 < density) (densitySmall : density < 1) :
    MapsTo (rosserCellLabel left density) (Icc 0 1) (Icc left (left / (1 - density))) := by
  intro draw member
  have lower : 1 - density ≤ 1 - density * draw := by
    have := mul_le_mul_of_nonneg_left member.2 densityPositive.le
    linarith
  have denominatorPositive : 0 < 1 - density * draw := (sub_pos.mpr densitySmall).trans_le lower
  have denominatorUpper : 1 - density * draw ≤ 1 := by
    linarith only [mul_nonneg densityPositive.le member.1]
  constructor
  · exact (le_div_iff₀ denominatorPositive).mpr (by
      simpa using mul_le_mul_of_nonneg_left denominatorUpper leftPositive.le)
  · exact div_le_div_of_nonneg_left leftPositive.le (sub_pos.mpr densitySmall) lower

private theorem label_draw_eq {left density label : ℝ}
    (leftPositive : 0 < left) (densityPositive : 0 < density) (labelPositive : 0 < label) :
    rosserCellLabel left density (rosserCellDraw left density label) = label := by
  have denom : 1 - density * rosserCellDraw left density label = left / label := by
    unfold rosserCellDraw
    field_simp [densityPositive.ne', labelPositive.ne'] <;> ring
  unfold rosserCellLabel
  rw [denom]
  field_simp [leftPositive.ne', labelPositive.ne']

private theorem draw_label_eq {left density draw : ℝ}
    (leftPositive : 0 < left) (densityPositive : 0 < density) (densitySmall : density < 1)
    (member : draw ∈ Icc (0 : ℝ) 1) :
    rosserCellDraw left density (rosserCellLabel left density draw) = draw := by
  have denominatorPositive : 0 < 1 - density * draw := by
    have := mul_le_mul_of_nonneg_left member.2 densityPositive.le
    linarith
  unfold rosserCellDraw rosserCellLabel
  field_simp [leftPositive.ne', densityPositive.ne', denominatorPositive.ne'] <;> ring

/-- In a physical cell the weighted uniform draw becomes `left / label²`
times Lebesgue measure. The arbitrary scalar also gives exactly `1 / label²`
for the last failed test, after dividing out its survival product. -/
theorem integral_rosserCell_change {left density : ℝ}
    (leftPositive : 0 < left) (densityPositive : 0 < density) (densitySmall : density < 1)
    (coefficient : ℝ) (integrand : ℝ → ℝ) :
    (∫ draw in Icc (0 : ℝ) 1,
      coefficient * density * integrand (rosserCellLabel left density draw)) =
    ∫ label in Icc left (left / (1 - density)),
      coefficient * (left / label ^ 2) * integrand label := by
  let cell := Icc left (left / (1 - density))
  have labelPositive {label : ℝ} (member : label ∈ cell) : 0 < label :=
    leftPositive.trans_le member.1
  have image : rosserCellDraw left density '' cell = Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm
    · rintro draw ⟨label, member, rfl⟩
      exact draw_maps_cell leftPositive densityPositive densitySmall member
    · intro draw member
      exact ⟨rosserCellLabel left density draw,
        label_maps_draw leftPositive densityPositive densitySmall member,
        draw_label_eq leftPositive densityPositive densitySmall member⟩
  have injective : InjOn (rosserCellDraw left density) cell := by
    intro first firstMember second secondMember equal
    have lifted := congrArg (rosserCellLabel left density) equal
    simpa only [label_draw_eq leftPositive densityPositive (labelPositive firstMember),
      label_draw_eq leftPositive densityPositive (labelPositive secondMember)] using lifted
  have derivative : ∀ label ∈ cell, HasDerivWithinAt (rosserCellDraw left density)
      (left / (density * label ^ 2)) cell label :=
    fun _ member => (inverseCell_derivative densityPositive (labelPositive member)).hasDerivWithinAt
  have transformed := integral_image_eq_integral_abs_deriv_smul
    (show MeasurableSet cell from measurableSet_Icc) derivative injective
    (fun draw => coefficient * density * integrand (rosserCellLabel left density draw))
  rw [image] at transformed
  refine transformed.trans (setIntegral_congr_fun measurableSet_Icc ?_)
  intro label member
  have positive := labelPositive member
  change |left / (density * label ^ 2)| •
      (coefficient * density * integrand (rosserCellLabel left density (rosserCellDraw left density label))) =
    coefficient * (left / label ^ 2) * integrand label
  rw [smul_eq_mul, abs_of_pos (div_pos leftPositive (mul_pos densityPositive (pow_pos positive _))),
    label_draw_eq leftPositive densityPositive positive]
  field_simp [densityPositive.ne', positive.ne'] <;> ring

theorem rosserCell_preceding_density_le {left label : ℝ} (leftPositive : 0 < left)
    (withinCell : left ≤ label) : left / label ^ 2 ≤ 1 / label := by
  have labelPositive := leftPositive.trans_le withinCell
  rw [div_le_div_iff₀ (pow_pos labelPositive _) labelPositive]
  nlinarith only [mul_nonneg labelPositive.le (sub_nonneg.mpr withinCell)]

theorem rosserCell_last_density {left label : ℝ} (leftPositive : 0 < left) :
    (1 / left) * (left / label ^ 2) = 1 / label ^ 2 := by
  rw [← mul_div_assoc, div_mul_cancel₀ _ leftPositive.ne']

/-- The actual normalized prime draw has exactly the cell label used by the
change of variable. Its numerator is the cutoff volume divided by the volume
immediately before the sampled prime. -/
theorem ordinaryPhysicalLabel_eq_rosserCellLabel {length : ℝ} (lengthPositive : 0 < length)
    (sample : ℕ → ℝ) (prime : ℕ) :
    ordinaryPhysicalLabel length sample prime / ((3 / 32 : ℝ) * length) =
      rosserCellLabel
        (ordinaryPrimeVolumeBefore (Real.exp ((3 / 32 : ℝ) * length)) /
          ordinaryPrimeVolumeBefore prime)
        (1 / ((prime : ℝ) - 1)) (sample prime) := by
  have scalePositive : 0 < (3 / 32 : ℝ) * length := mul_pos (by norm_num) lengthPositive
  unfold ordinaryPhysicalLabel rosserCellLabel
  rw [show 1 / ((prime : ℝ) - 1) * sample prime = sample prime / ((prime : ℝ) - 1) by ring]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ scalePositive.ne', div_div]

#print axioms integral_rosserCell_change
#print axioms rosserCell_preceding_density_le
#print axioms rosserCell_last_density
#print axioms ordinaryPhysicalLabel_eq_rosserCellLabel

end

end UnifiedSievePilot
