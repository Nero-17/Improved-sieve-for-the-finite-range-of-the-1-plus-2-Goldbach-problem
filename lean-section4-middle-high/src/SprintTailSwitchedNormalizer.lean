import SprintTailSwitchedRadius

namespace UnifiedSievePilot

/-- From a positive old-radius numerator bound and the Selberg lower
normalizer at the actual radius, transfer any inverse normalizer power.
The principal uses power one and the frequency terms use power two. -/
theorem sprintTailSwitched_normalizedTerm_le {length coefficient denominator numerator price : ℝ}
    (lengthLower : 280 ≤ length) (coefficientPositive : 0 < coefficient)
    (denominatorLower : coefficient * (Real.log (switchedRadius length) + 2.535) ≤ denominator)
    (numeratorNonneg : 0 ≤ numerator) (power : ℕ)
    (oldPrice : numerator / (coefficient * (0.2375 * length - 1.465)) ^ power ≤ price) :
    numerator / denominator ^ power ≤ sprintSwitchedRadiusFactor ^ power * price := by
  have oldShift : 0 < 0.2375 * length - 1.465 := by linarith only [lengthLower]
  have newShift : 0 < Real.log (switchedRadius length) + 2.535 := by
    linarith only [sprintSwitched_actualRadiusLog_tail lengthLower]
  have oldPositive := mul_pos coefficientPositive oldShift
  have newPositive := mul_pos coefficientPositive newShift
  have denominatorPositive := newPositive.trans_le denominatorLower
  have ratio : (coefficient * (0.2375 * length - 1.465)) / denominator ≤ sprintSwitchedRadiusFactor := by
    calc
      _ ≤ (coefficient * (0.2375 * length - 1.465)) /
          (coefficient * (Real.log (switchedRadius length) + 2.535)) :=
        div_le_div_of_nonneg_left oldPositive.le newPositive denominatorLower
      _ = (0.2375 * length - 1.465) / (Real.log (switchedRadius length) + 2.535) := by
        field_simp [coefficientPositive.ne', newShift.ne']
      _ ≤ _ := sprintSwitched_actualNormalizerRatio_le (by linarith only [lengthLower])
  have ratioNonneg := div_nonneg oldPositive.le denominatorPositive.le
  have oldPriceNonneg := div_nonneg numeratorNonneg (pow_nonneg oldPositive.le power)
  have factorNonneg : 0 ≤ sprintSwitchedRadiusFactor := ratioNonneg.trans ratio
  calc
    _ = (coefficient * (0.2375 * length - 1.465) / denominator) ^ power *
        (numerator / (coefficient * (0.2375 * length - 1.465)) ^ power) := by
      rw [div_pow]
      field_simp [pow_ne_zero _ oldPositive.ne', pow_ne_zero _ denominatorPositive.ne'] <;> ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ ratioNonneg ratio power) oldPrice oldPriceNonneg
      (pow_nonneg factorNonneg power)

#print axioms sprintTailSwitched_normalizedTerm_le

end UnifiedSievePilot
