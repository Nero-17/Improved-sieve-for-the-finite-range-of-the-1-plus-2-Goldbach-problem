import PilotBudgetAssembly

namespace UnifiedSievePilot

open Real Set

noncomputable section

def centralCubicTaylor (value : ℝ) : ℝ :=
  1 + value + value ^ 2 / 2 + value ^ 3 / 6

/-- The distribution allowance on the actual ordinary weights of the middle range. -/
def centralDistributionPrice (length : ℝ) : ℝ :=
  (1.157 + 0.69 * (length - 108) / (length - 66)) /
    (length + 0.0007 * (length - 90) * (length - 108))

/-- The radial, long-window, and two spectral allowances in the cubic switched bound. -/
def centralSwitchedPrice (length : ℝ) : ℝ :=
  1.78108 * (3 / 32) * (0.27629 * length - 1.345) /
      ((1 - 0.000222) * (0.2375 * length - 1.465)) + 0.000046382 +
    0.001193 * (90 / length) / centralCubicTaylor (3 * (length - 90) / 64) +
    0.004671 / centralCubicTaylor (0.0141 * (length - 90)) +
    0.005212 / centralCubicTaylor (0.105 * (length - 90))

def centralRequiredPrice (length : ℝ) : ℝ :=
  0.207559680 + centralDistributionPrice length + centralSwitchedPrice length

/-- The six finite checks on the first-rejection integrals are stated at the
right endpoints of the manuscript's comparison intervals. -/
structure CentralPrincipalEndpoints (continuousPrincipal : ℝ → ℝ) : Prop where
  at105 : 0.424013 ≤ continuousPrincipal (25.2 / 105)
  at120 : 0.421535 ≤ continuousPrincipal (25.2 / 120)
  at140 : 0.419130 ≤ continuousPrincipal (25.2 / 140)
  at165 : 0.417187 ≤ continuousPrincipal (25.2 / 165)
  at200 : 0.415352 ≤ continuousPrincipal (25.2 / 200)
  at285 : 0.412488 ≤ continuousPrincipal (25.2 / 285)

private theorem central_cutoff_mem {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 285) :
    25.2 / length ∈ Icc (25.2 / 285 : ℝ) (25.2 / 90) := by
  have positive : 0 < length := by linarith only [lower]
  exact ⟨div_le_div_of_nonneg_left (by norm_num) positive upper,
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) lower⟩

private theorem central_interval_margin {continuousPrincipal : ℝ → ℝ}
    (principalMonotone : MonotoneOn continuousPrincipal (Icc (25.2 / 285 : ℝ) (25.2 / 90)))
    (priceAntitone : AntitoneOn centralRequiredPrice (Icc (90 : ℝ) 285))
    {left right length ordinaryBound requiredBound : ℝ}
    (leftInRange : 90 ≤ left) (rightInRange : right ≤ 285)
    (leftBound : left ≤ length) (rightBound : length ≤ right)
    (principalAtRight : ordinaryBound ≤ continuousPrincipal (25.2 / right))
    (priceAtLeft : centralRequiredPrice left ≤ requiredBound)
    (margin : 0.000317 ≤ ordinaryBound - requiredBound) :
    0.000317 ≤ continuousPrincipal (25.2 / length) - centralRequiredPrice length := by
  have lengthLower := leftInRange.trans leftBound
  have lengthUpper := rightBound.trans rightInRange
  have rightLower := lengthLower.trans rightBound
  have cutoffOrder : 25.2 / right ≤ 25.2 / length :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [lengthLower]) rightBound
  have principalBound := principalAtRight.trans (principalMonotone
    (central_cutoff_mem rightLower rightInRange) (central_cutoff_mem lengthLower lengthUpper) cutoffOrder)
  have priceBound := (priceAntitone ⟨leftInRange, leftBound.trans lengthUpper⟩
    ⟨lengthLower, lengthUpper⟩ leftBound).trans priceAtLeft
  linarith only [principalBound, priceBound, margin]

/-- Every point of the middle range inherits the checked margin of one of
the six closed intervals, using opposite endpoints for the two estimates. -/
theorem central_continuous_margin_of_endpoints {continuousPrincipal : ℝ → ℝ}
    (principalMonotone : MonotoneOn continuousPrincipal (Icc (25.2 / 285 : ℝ) (25.2 / 90)))
    (priceAntitone : AntitoneOn centralRequiredPrice (Icc (90 : ℝ) 285))
    (endpoints : CentralPrincipalEndpoints continuousPrincipal)
    {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 285) :
    0.000317 ≤ continuousPrincipal (25.2 / length) - centralRequiredPrice length := by
  by_cases through105 : length ≤ 105
  · exact central_interval_margin principalMonotone priceAntitone le_rfl (by norm_num)
      lower through105 endpoints.at105 (requiredBound := 0.423093)
      (by norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor])
      (by norm_num)
  have above105 := le_of_lt (lt_of_not_ge through105)
  by_cases through120 : length ≤ 120
  · exact central_interval_margin principalMonotone priceAntitone (by norm_num) (by norm_num)
      above105 through120 endpoints.at120 (requiredBound := 0.420428)
      (by norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor])
      (by norm_num)
  have above120 := le_of_lt (lt_of_not_ge through120)
  by_cases through140 : length ≤ 140
  · exact central_interval_margin principalMonotone priceAntitone (by norm_num) (by norm_num)
      above120 through140 endpoints.at140 (requiredBound := 0.418672)
      (by norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor])
      (by norm_num)
  have above140 := le_of_lt (lt_of_not_ge through140)
  by_cases through165 : length ≤ 165
  · exact central_interval_margin principalMonotone priceAntitone (by norm_num) (by norm_num)
      above140 through165 endpoints.at165 (requiredBound := 0.416631)
      (by norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor])
      (by norm_num)
  have above165 := le_of_lt (lt_of_not_ge through165)
  by_cases through200 : length ≤ 200
  · exact central_interval_margin principalMonotone priceAntitone (by norm_num) (by norm_num)
      above165 through200 endpoints.at200 (requiredBound := 0.414480)
      (by norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor])
      (by norm_num)
  exact central_interval_margin principalMonotone priceAntitone (by norm_num) le_rfl
    (le_of_lt (lt_of_not_ge through200)) upper endpoints.at285 (requiredBound := 0.412171)
    (by norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor])
    (by norm_num)

/-- The exact actual-score inequality, after the two physical comparisons
have been established with the same cutoff, missing-prime allowance and scale. -/
theorem central_actual_margin_of_comparisons {N : ℕ} {continuousPrincipal : ℝ → ℝ}
    {omittedPrimeAllowance : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (principalMonotone : MonotoneOn continuousPrincipal (Icc (25.2 / 285 : ℝ) (25.2 / 90)))
    (priceAntitone : AntitoneOn centralRequiredPrice (Icc (90 : ℝ) 285))
    (endpoints : CentralPrincipalEndpoints continuousPrincipal)
    (ordinary :
      (continuousPrincipal (25.2 / log (N : ℝ)) - 0.207559680 - centralDistributionPrice (log (N : ℝ))) *
        sieveScale N + omittedPrimeAllowance ≤ actualOrdinaryScore N)
    (switched : actualSwitchedScore N ≤
      centralSwitchedPrice (log (N : ℝ)) * sieveScale N + omittedPrimeAllowance) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have scalePositive := sieveScale_pos numberPositive
  have margin := central_continuous_margin_of_endpoints principalMonotone priceAntitone endpoints lower upper
  have strict := mul_lt_mul_of_pos_right ((show (3 / 10000 : ℝ) < 0.000317 by norm_num).trans_le margin)
    scalePositive
  simp only [centralRequiredPrice, sub_mul, add_mul] at strict ordinary
  have actualMargin : (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
    linarith only [strict, ordinary, switched]
  have positiveMargin := mul_pos (by norm_num : (0 : ℝ) < 3 / 10000) scalePositive
  exact ⟨actualMargin, representation_of_actual_scores lengthPositive (sub_pos.mp (positiveMargin.trans actualMargin))⟩

#print axioms central_continuous_margin_of_endpoints
#print axioms central_actual_margin_of_comparisons

end

end UnifiedSievePilot
