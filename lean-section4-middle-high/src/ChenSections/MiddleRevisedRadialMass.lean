import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

noncomputable section

private def exponentialDifference (rate v : ℝ) : ℝ :=
  Real.exp (-rate * v) - Real.exp (-(rate + 1) * v)

private theorem exponentialDifference_integrable {rate : ℝ} (positive : 0 < rate) :
    IntegrableOn (exponentialDifference rate) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos positive) 0).sub
    (integrableOn_exp_mul_Ioi (show -(rate + 1) < 0 by linarith) 0)

private theorem exponentialDifference_integral {rate : ℝ} (positive : 0 < rate) :
    (∫ v in Ioi (0 : ℝ), exponentialDifference rate v) = 1 / rate - 1 / (rate + 1) := by
  have first := integrableOn_exp_mul_Ioi (neg_neg_of_pos positive) 0
  have second := integrableOn_exp_mul_Ioi (show -(rate + 1) < 0 by linarith) 0
  unfold exponentialDifference
  rw [integral_sub first second, integral_exp_mul_Ioi (neg_neg_of_pos positive) 0,
    integral_exp_mul_Ioi (show -(rate + 1) < 0 by linarith) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

private theorem exponentialDifference_mul_exp (rate shift v : ℝ) :
    exponentialDifference rate v * Real.exp (-shift * v) = exponentialDifference (rate + shift) v := by
  unfold exponentialDifference
  rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

/-- The radial density after replacing `log (1 - x)` by the quartic bound,
on the positive half-line where `x = exp (-v)`. -/
def quarticRadialDensity (length v : ℝ) : ℝ :=
  (Real.exp (-2 * v) - Real.exp (-3 * v)) *
    (1 - (Real.exp (-v) + Real.exp (-2 * v) / 2 + Real.exp (-3 * v) / 3 +
      Real.exp (-4 * v) / 4) / length)

private theorem quarticRadialDensity_expansion (length v : ℝ) :
    quarticRadialDensity length v = exponentialDifference 2 v - length⁻¹ *
      (exponentialDifference 3 v + 2⁻¹ * exponentialDifference 4 v +
        3⁻¹ * exponentialDifference 5 v + 4⁻¹ * exponentialDifference 6 v) := by
  have base : Real.exp (-2 * v) - Real.exp (-3 * v) = exponentialDifference 2 v := by
    norm_num [exponentialDifference]
  have expOne : Real.exp (-v) = Real.exp (-(1 : ℝ) * v) := by rw [neg_one_mul]
  calc
    _ = exponentialDifference 2 v - length⁻¹ *
        (exponentialDifference 2 v * Real.exp (-(1 : ℝ) * v) +
          2⁻¹ * (exponentialDifference 2 v * Real.exp (-2 * v)) +
          3⁻¹ * (exponentialDifference 2 v * Real.exp (-3 * v)) +
          4⁻¹ * (exponentialDifference 2 v * Real.exp (-4 * v))) := by
      rw [quarticRadialDensity, base, expOne]
      ring
    _ = _ := by
      simp only [exponentialDifference_mul_exp]
      norm_num

/-- The quartic radial mass in the normalization used in the revised section. -/
theorem quarticRadialDensity_mass (length : ℝ) :
    6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v) = 1 - 79 / (105 * length) := by
  have e2 := exponentialDifference_integrable (by norm_num : (0 : ℝ) < 2)
  have e3 := exponentialDifference_integrable (by norm_num : (0 : ℝ) < 3)
  have e4 := (exponentialDifference_integrable (by norm_num : (0 : ℝ) < 4)).const_mul ((2 : ℝ)⁻¹)
  have e5 := (exponentialDifference_integrable (by norm_num : (0 : ℝ) < 5)).const_mul ((3 : ℝ)⁻¹)
  have e6 := (exponentialDifference_integrable (by norm_num : (0 : ℝ) < 6)).const_mul ((4 : ℝ)⁻¹)
  have e34 : IntegrableOn (fun v => exponentialDifference 3 v + 2⁻¹ * exponentialDifference 4 v)
      (Ioi (0 : ℝ)) := e3.add e4
  have e345 : IntegrableOn (fun v => exponentialDifference 3 v + 2⁻¹ * exponentialDifference 4 v +
      3⁻¹ * exponentialDifference 5 v) (Ioi (0 : ℝ)) := e34.add e5
  have correction : IntegrableOn (fun v => length⁻¹ * (exponentialDifference 3 v +
      2⁻¹ * exponentialDifference 4 v + 3⁻¹ * exponentialDifference 5 v + 4⁻¹ * exponentialDifference 6 v))
      (Ioi (0 : ℝ)) := (e345.add e6).const_mul _
  simp_rw [quarticRadialDensity_expansion]
  rw [integral_sub e2 correction, integral_const_mul, integral_add e345 e6, integral_add e34 e5,
    integral_add e3 e4]
  simp_rw [integral_const_mul]
  rw [exponentialDifference_integral (by norm_num : (0 : ℝ) < 2),
    exponentialDifference_integral (by norm_num : (0 : ℝ) < 3),
    exponentialDifference_integral (by norm_num : (0 : ℝ) < 4),
    exponentialDifference_integral (by norm_num : (0 : ℝ) < 5),
    exponentialDifference_integral (by norm_num : (0 : ℝ) < 6)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms quarticRadialDensity_mass

end

end ChenSections.MiddleRevised
