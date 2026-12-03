import SprintCentralOrdinaryEarlyFrozenRate
import Mathlib.Analysis.Convex.Deriv

namespace UnifiedSievePilot

open Real Set ChenSections.LowerRowProof

noncomputable section

def centralEarlyConductorDiscount (length : ℝ) : ℝ :=
  0.600001 + (50 / 193) * ((centralEarlyTestedSlope : ℝ) * length + log 105 / 2) -
    4 * (50 / 193) - 0.6575

def centralEarlyNormalizationRate (length : ℝ) : ℝ :=
  (15 * (3 / 32) / 0.7397) * (length * centralEarlyConductorDiscount length *
    exp (((centralEarlyTestedSlope : ℝ) - 0.5) * length))

private theorem centralEarly_log105_lower : (4.652 : ℝ) ≤ log 105 := by
  have enclosed := ((centralEarlyNaturalLog 105).sound (by decide +kernel)).1
  have rational : (4.652 : ℚ) ≤ (centralEarlyNaturalLog 105).lo := by decide +kernel
  have cast := (Rat.cast_le (K := ℝ)).mpr rational
  simp only [Rat.cast_ofScientific] at cast
  exact cast.trans enclosed

private theorem centralEarly_conductorDiscount_lower {length : ℝ} (lower : 90 ≤ length) :
    (10.625 : ℝ) ≤ centralEarlyConductorDiscount length := by
  unfold centralEarlyConductorDiscount
  norm_num [centralEarlyTestedSlope]
  linarith only [lower, centralEarly_log105_lower]

private theorem centralEarly_discount_derivative (length : ℝ) :
    HasDerivAt centralEarlyConductorDiscount (50 / 193 * (centralEarlyTestedSlope : ℝ)) length := by
  convert ((hasDerivAt_id' length).const_mul (50 / 193 * (centralEarlyTestedSlope : ℝ))).add_const
    (centralEarlyConductorDiscount 0) using 1
  · funext height
    unfold centralEarlyConductorDiscount
    ring
  · ring

private theorem centralEarly_normalizationRate_derivative (length : ℝ) :
    HasDerivAt centralEarlyNormalizationRate
      ((15 * (3 / 32) / 0.7397) *
        (((1 + ((centralEarlyTestedSlope : ℝ) - 0.5) * length) *
          centralEarlyConductorDiscount length + length * (50 / 193 * (centralEarlyTestedSlope : ℝ))) *
          exp (((centralEarlyTestedSlope : ℝ) - 0.5) * length))) length := by
  have affine : HasDerivAt (fun height : ℝ => ((centralEarlyTestedSlope : ℝ) - 0.5) * height)
      ((centralEarlyTestedSlope : ℝ) - 0.5) length := by
    simpa only [mul_one] using
      (hasDerivAt_id' length).const_mul ((centralEarlyTestedSlope : ℝ) - 0.5)
  have e := (Real.hasDerivAt_exp _).comp length affine
  have front := (hasDerivAt_id' length).fun_mul (centralEarly_discount_derivative length)
  convert (front.fun_mul e).const_mul (15 * (3 / 32) / 0.7397) using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

theorem centralEarlyNormalizationRate_antitone : AntitoneOn centralEarlyNormalizationRate (Ici 90) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun length _ => (centralEarly_normalizationRate_derivative length).continuousAt.continuousWithinAt
  · exact fun length _ => (centralEarly_normalizationRate_derivative length).differentiableAt.differentiableWithinAt
  · intro length member
    have large : 90 ≤ length := interior_subset member
    rw [(centralEarly_normalizationRate_derivative length).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    have negativeFactor : 1 + ((centralEarlyTestedSlope : ℝ) - 0.5) * length ≤ 0 := by
      norm_num [centralEarlyTestedSlope]
      linarith only [large]
    have discount := mul_le_mul_of_nonpos_left (centralEarly_conductorDiscount_lower large) negativeFactor
    refine (add_le_add discount (le_refl (length * (50 / 193 * (centralEarlyTestedSlope : ℝ))))).trans ?_
    norm_num [centralEarlyTestedSlope]
    linarith only [large]

private def centralEarlyNormalizationAnchorBound : Bound (centralEarlyNormalizationRate 90) :=
  let slope := (Bound.exact centralEarlyTestedSlope).round
  let log105 := centralEarlyNaturalLog 105
  let conductor := ((slope.mul (Bound.exact 90)).add (log105.divPos (Bound.exact 2))).round
  let discount := ((((Bound.exact (50 / 193)).mul conductor).add
    (Bound.exact 0.600001)).sub (Bound.exact (4 * (50 / 193)))).sub (Bound.exact 0.6575)
  let exponential := centralLateAPExp (((slope.sub (Bound.exact 0.5)).mul (Bound.exact 90)).round)
  let normalization := Bound.exact (15 * (3 / 32) / 0.7397)
  (normalization.mul (((Bound.exact 90).mul discount).mul exponential)).round.transport (by
    unfold centralEarlyNormalizationRate centralEarlyConductorDiscount
    push_cast
    ring)

private theorem centralEarlyNormalizationRate_at90 : centralEarlyNormalizationRate 90 ≤ 224.585 := by
  have enclosed := (centralEarlyNormalizationAnchorBound.sound (by decide +kernel)).2
  have rational : centralEarlyNormalizationAnchorBound.hi ≤ (224.585 : ℚ) := by decide +kernel
  exact enclosed.trans (by simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr rational)

theorem centralEarlyNormalizationRate_le {length : ℝ} (lower : 90 ≤ length) :
    centralEarlyNormalizationRate length ≤ 224.585 :=
  (centralEarlyNormalizationRate_antitone (by norm_num : (90 : ℝ) ∈ Ici 90) lower lower).trans
    centralEarlyNormalizationRate_at90

#print axioms centralEarlyNormalizationRate_le

end
end UnifiedSievePilot
