import SprintCentralOrdinaryLateAPIntegral
import SprintCentralOrdinaryEarlyAPScale
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open MeasureTheory Real

open private centralLateAbsoluteColumns_integral from SprintCentralOrdinaryLateAPIntegral

noncomputable section

/-- The actual uniform average preserves the early column-wise absolute AP
bound, with the sample-independent secondary price paid in the same scale. -/
theorem centralOrdinaryEarly_signed_of_pointwise {N : ℕ} {residual : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (sampleMass : (↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) → ℝ)
    (integrable : Integrable sampleMass (uniformLabelDraws _))
    (nonnegative : ∀ᵐ points ∂uniformLabelDraws _, 0 ≤ sampleMass points)
    (averageUpper : 224.585 * (∫ points, sampleMass points ∂uniformLabelDraws _) ≤
      centralEarlyOrdinaryAPEnvelope (log (N : ℝ)) - 0.000746 * exp (-0.14 * (log (N : ℝ) - 90)))
    (residualBound : residual ≤ (0.000746 * exp (-0.14 * (log (N : ℝ) - 90))) * sieveScale N)
    (pointwise : ∀ᵐ points ∂uniformLabelDraws _,
      centralLateAbsoluteColumns N points ≤ centralEarlyAPMainFactor N * sampleMass points + residual) :
    -((0.00908610 + (log (N : ℝ) - 90) / 18 * (0.01217801 - 0.00908610)) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let draws := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure draws := uniformLabelDraws_probability coordinates
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthPositive : 0 < length := by linarith only [lower]
  obtain ⟨actualIntegrable, triangle⟩ := centralLateAbsoluteColumns_integral (N := N) lengthPositive
  have budgetIntegrable : Integrable (fun points => centralEarlyAPMainFactor N * sampleMass points + residual) draws :=
    (integrable.const_mul _).add (integrable_const _)
  have budgetAverage :
      (∫ points, centralEarlyAPMainFactor N * sampleMass points + residual ∂draws) =
        centralEarlyAPMainFactor N * (∫ points, sampleMass points ∂draws) + residual := by
    rw [integral_add (integrable.const_mul _) (integrable_const _), integral_const_mul]
    have univ : draws.real Set.univ = 1 := by simp
    rw [integral_const, univ, one_smul]
  have mainBound :
      centralEarlyAPMainFactor N * (∫ points, sampleMass points ∂draws) ≤
        (centralEarlyOrdinaryAPEnvelope length - 0.000746 * exp (-0.14 * (length - 90))) * sieveScale N := by
    calc
      _ ≤ (224.585 * sieveScale N) * (∫ points, sampleMass points ∂draws) :=
        mul_le_mul_of_nonneg_right (centralEarlyAPMainFactor_le lower upper) (integral_nonneg_of_ae nonnegative)
      _ = (224.585 * (∫ points, sampleMass points ∂draws)) * sieveScale N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right averageUpper (sieveScale_pos positive).le
  have envelope : |centralSignedOrdinaryAPError N| ≤ centralEarlyOrdinaryAPEnvelope length * sieveScale N := by
    calc
      _ ≤ ∫ points, centralLateAbsoluteColumns N points ∂draws := triangle
      _ ≤ ∫ points, centralEarlyAPMainFactor N * sampleMass points + residual ∂draws :=
        integral_mono_ae actualIntegrable budgetIntegrable pointwise
      _ = _ := budgetAverage
      _ ≤ _ := by nlinarith only [add_le_add mainBound residualBound]
  exact (abs_le.mp (envelope.trans (mul_le_mul_of_nonneg_right
    (centralEarlyOrdinaryAPEnvelope_le_chord lower upper) (sieveScale_pos positive).le))).1

#print axioms centralOrdinaryEarly_signed_of_pointwise

end
end UnifiedSievePilot
