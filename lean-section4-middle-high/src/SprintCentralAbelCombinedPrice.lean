import SprintCentralAbelDensityBudget
import SprintCentralAbelLowActualPrice
import SprintTailBase

namespace UnifiedSievePilot

open Real

/-- Both actual Abel density bounds may use the proved .13 coefficient
inside the original combined paper charge. The low odd-prime telescoping
saving pays the difference. -/
theorem centralAbelLowHigh_le_paper {length : ℝ} (lower : 90 ≤ length) :
    (2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80)) * centralAbelLowFee length +
      (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
        (2 * (0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
          (exp ((21 / 80) * length) - 1)⁻¹) ≤
    sprintTailOrdinaryAbel length := by
  have paid := centralAbel_reducedCorrection_pays_density lower
  unfold sprintTailOrdinaryAbel sprintTailOrdinaryLowAbel sprintTailOrdinaryHighAbel centralAbelLowFee
  change _ ≤ (1.78108 * (3 / 32) / (0.475 - 21 / 80)) *
      (0.000222 + (0.12 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
        (exp ((3 / 32) * length) - 1)⁻¹) +
    (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
      (2 * (0.12 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
        (exp ((21 / 80) * length) - 1)⁻¹)
  simp only [one_div] at paid ⊢
  nlinarith only [paid]

#print axioms centralAbelLowHigh_le_paper

end UnifiedSievePilot
