import SprintCentralActualOrdinaryCertifiedPrincipal
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open ChenSections Finset Real

private theorem centralPrice_exp_lower {argument bound : ℚ}
    (nonnegative : 0 ≤ argument) (atMost : argument ≤ 32)
    (check : bound ≤ (ordinaryRationalExp argument 32 24).1) :
    (bound : ℝ) ≤ exp (argument : ℝ) :=
  (Rat.cast_le.mpr check).trans (ordinaryRationalExp_sound nonnegative atMost (by decide) (by decide)).1

private theorem centralPrice_density_antitone {right : ℝ} (lower : 189 / 8 ≤ right) :
    right / exp (right / 2) ≤ (189 / 8) / exp (189 / 16) := by
  have growth : right ≤ (189 / 8 : ℝ) * (1 + (right - 189 / 8) / 2) := by
    linarith only [lower]
  have tangent : 1 + (right - 189 / 8) / 2 ≤ exp ((right - 189 / 8) / 2) := by
    simpa only [add_comm] using add_one_le_exp ((right - 189 / 8) / 2)
  have exponential := growth.trans (mul_le_mul_of_nonneg_left tangent (by norm_num : (0 : ℝ) ≤ 189 / 8))
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _),
    show exp (right / 2) = exp (189 / 16) * exp ((right - 189 / 8) / 2) by
      rw [← exp_add]; congr 1; ring]
  calc
    _ ≤ ((189 / 8 : ℝ) * exp ((right - 189 / 8) / 2)) * exp (189 / 16) :=
      mul_le_mul_of_nonneg_right exponential (exp_pos _).le
    _ = _ := by ring

/-- The manuscript's common allowance for the marked Abel terms and the
ordinary terminal restoration, uniformly past the initial central endpoint. -/
theorem centralOrdinary_abel_add_restoration_le {length : ℝ} (lower : 90 ≤ length) :
    sprintTailOrdinaryAbel length + 0.306 * exp (-(3 / 32) * length) ≤ 0.000475762805 := by
  have expShort : (4616.998 : ℝ) ≤ exp (135 / 16) := by
    simpa only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat] using
      (centralPrice_exp_lower (argument := 135 / 16) (bound := 4616.998)
        (by norm_num) (by norm_num) (by decide +kernel))
  have expHalfLong : (134928.46 : ℝ) ≤ exp (189 / 16) := by
    simpa only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat] using
      (centralPrice_exp_lower (argument := 189 / 16) (bound := 134928.46)
        (by norm_num) (by norm_num) (by decide +kernel))
  have expLong : (18205689644 : ℝ) ≤ exp (189 / 8) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (centralPrice_exp_lower (argument := 189 / 8) (bound := 18205689644)
        (by norm_num) (by norm_num) (by decide +kernel))
  have shortBound : (4616.998 : ℝ) ≤ exp ((3 / 32) * length) :=
    expShort.trans (exp_le_exp.mpr (by linarith only [lower]))
  have longBound : (18205689644 : ℝ) ≤ exp ((21 / 80) * length) :=
    expLong.trans (exp_le_exp.mpr (by linarith only [lower]))
  have density : 0.12 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) ≤
      0.12 * ((189 / 8) / 134928.46) := by
    rw [show -((21 / 80 : ℝ) * length) / 2 = -((21 / 80) * length / 2) by ring,
      exp_neg, mul_assoc, ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (centralPrice_density_antitone (by linarith only [lower])).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) expHalfLong)
  have shortInverse : (exp ((3 / 32) * length) - 1)⁻¹ ≤ (4616.998 - 1 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (sub_le_sub_right shortBound 1)
  have longInverse : (exp ((21 / 80) * length) - 1)⁻¹ ≤ (18205689644 - 1 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (sub_le_sub_right longBound 1)
  have restoration : 0.306 * exp (-(3 / 32) * length) ≤ 0.306 / (4616.998 : ℝ) := by
    rw [show -(3 / 32 : ℝ) * length = -((3 / 32) * length) by ring,
      exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) shortBound
  unfold sprintTailOrdinaryAbel sprintTailOrdinaryLowAbel sprintTailOrdinaryHighAbel
  let markedDensity := (0.12 : ℝ) * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)
  change
    (1.78108 * (3 / 32) / (0.475 - 21 / 80)) *
      (0.000222 + markedDensity + (exp ((3 / 32) * length) - 1)⁻¹) +
    (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
      (2 * markedDensity + (exp ((21 / 80) * length) - 1)⁻¹) +
    0.306 * exp (-(3 / 32) * length) ≤ 0.000475762805
  change markedDensity ≤ _ at density
  norm_num at density shortInverse longInverse restoration ⊢
  linarith only [density, shortInverse, longInverse, restoration]

#print axioms centralOrdinary_abel_add_restoration_le

/-- Close the actual ordinary bound from the three physical error estimates.
The fixed terminal rate and the joint Abel allowance are paid internally. -/
theorem centralActualOrdinary_of_AP_budget [GeneralizedRiemannHypothesis]
    {N : ℕ} {bases : Finset ℕ} {rootCost markCost : ℝ}
    (even : Even N) (lower : 90 ≤ log (N : ℝ))
    (basesPrime : ∀ prime ∈ bases, prime.Prime)
    (root : -(rootCost * sieveScale N) ≤ centralOrdinaryRootAPError N bases)
    (marked : (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryLowMarkAPError N mark bases) / 2 ≤ markCost * sieveScale N)
    (selberg : ∀ mark ∈ ordinaryPrunedHighMarkIndices N,
        ordinaryPrunedSievedColumn N mark bases ≤
          (2 * exp eulerMascheroniConstant * (3 / 32) /
            (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N)
    (terminal : ordinaryTerminalCost N bases ≤ (0.306 * exp (-(3 / 32) * log (N : ℝ))) * sieveScale N)
    (distribution : rootCost + markCost ≤ centralDistributionPrice (log (N : ℝ))) :
    (continuousRosserNetPrincipal (25.2 / log (N : ℝ)) - 0.207559680 -
      centralDistributionPrice (log (N : ℝ))) * sieveScale N + sampleOmittedRefund N ≤
    actualOrdinaryScore N :=
  centralActualOrdinary_of_certified_principal even lower basesPrime root marked selberg terminal
    (by linarith only [distribution, centralOrdinary_abel_add_restoration_le lower])

#print axioms centralActualOrdinary_of_AP_budget

end UnifiedSievePilot
