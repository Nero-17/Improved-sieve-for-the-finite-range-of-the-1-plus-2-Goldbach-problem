import SwitchedLongAtomPayment
import SwitchedMellinProfile

namespace UnifiedSievePilot

open Real Finset ChenMiddle.Conversion ChenSections.SectionFourPrincipal ChenSections.MiddleRevised
open scoped Classical

noncomputable section

theorem switchedLongRamp_eq_physical {length : ℝ} (positive : 0 < length) (p : ℕ) :
    longColumnLowerRamp ((31 / 96) * length) ((65 / 192) * length) (log (p : ℝ)) =
      revisedUpperLongWeight length p := by
  unfold revisedUpperLongWeight longColumnLowerRamp
  have common :
      (log (p : ℝ) - (31 / 96) * length) / ((65 / 192) * length - (31 / 96) * length) =
      (log (p : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96) := by
    have width : ((65 / 192 : ℝ) * length - (31 / 96) * length) ≠ 0 := by linarith
    field_simp [positive.ne', width]
    <;> ring
  rw [common]

/-- At an actual ordered prime triple, multiplying the Mellin profile by
the product ratio gives exactly the long-column quartic radial density. -/
theorem switchedQuarticDensity_eq_physicalWeight {N q r s : ℕ}
    (qPositive : 0 < q) (rPositive : 0 < r) (sPositive : 0 < s) (productBelow : q * r * s < N) :
    quadraticProfile (log (N : ℝ)) 4 (((q * r * s : ℕ) : ℝ) / N) =
      ((N : ℝ) / q) * longQuarticPrimePairWeight (log (N : ℝ)) (log (N : ℝ) - log (q : ℝ)) r s := by
  have NPositive : 0 < N := (Nat.mul_pos (Nat.mul_pos qPositive rPositive) sPositive).trans productBelow
  have positiveN : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have positiveQ : (0 : ℝ) < q := Nat.cast_pos.mpr qPositive
  have positiveR : (0 : ℝ) < r := Nat.cast_pos.mpr rPositive
  have positiveS : (0 : ℝ) < s := Nat.cast_pos.mpr sPositive
  let gap := log (N : ℝ) - log (q : ℝ) - log (s : ℝ) - log (r : ℝ)
  let ratio := ((q : ℝ) * r * s) / N
  have productBound : (q : ℝ) * r * s < N := by exact_mod_cast productBelow
  have ratioPositive : 0 < ratio := div_pos (by positivity) positiveN
  have ratioLess : ratio < 1 := (div_lt_one positiveN).mpr productBound
  have expGap : exp (-gap) = ratio := by
    rw [show -gap = ((log (q : ℝ) + log (r : ℝ)) + log (s : ℝ)) - log (N : ℝ) by unfold gap; ring,
      exp_sub, exp_add, exp_add, exp_log positiveQ, exp_log positiveR, exp_log positiveS, exp_log positiveN]
  have gapPositive : 0 < gap := by
    have h : exp (-gap) < exp 0 := by rw [expGap, exp_zero]; exact ratioLess
    have neg := exp_lt_exp.mp h
    linarith only [neg]
  have exponentialPower (n : ℕ) : exp (-(n : ℝ) * gap) = ratio ^ n := by
    rw [show -(n : ℝ) * gap = (n : ℝ) * (-gap) by ring, exp_nat_mul, expGap]
  have density :
      quarticRadialDensity (log (N : ℝ)) gap = ratio * quadraticProfile (log (N : ℝ)) 4 ratio := by
    have expTwo : exp (-2 * gap) = ratio ^ 2 := by exact_mod_cast exponentialPower 2
    have expThree : exp (-3 * gap) = ratio ^ 3 := by exact_mod_cast exponentialPower 3
    have expFour : exp (-4 * gap) = ratio ^ 4 := by exact_mod_cast exponentialPower 4
    unfold quarticRadialDensity quadraticProfile quadraticWeight
    rw [ite_eq_left ⟨ratioPositive.le, ratioLess.le⟩, expGap, expTwo, expThree, expFour]
    norm_num [Finset.sum_range_succ]
    ring
  have castProduct : ((q * r * s : ℕ) : ℝ) = (q : ℝ) * r * s := by push_cast; rfl
  unfold longQuarticPrimePairWeight longColumnQuarticWeight
  change quadraticProfile (log (N : ℝ)) 4 (((q * r * s : ℕ) : ℝ) / N) =
    (N : ℝ) / q * (quarticRadialDensity (log (N : ℝ)) (max 0 gap) / r / s)
  rw [castProduct, max_eq_right gapPositive.le, density]
  change quadraticProfile (log (N : ℝ)) 4 ratio =
    (N : ℝ) / q * (ratio * quadraticProfile (log (N : ℝ)) 4 ratio / r / s)
  unfold ratio
  field_simp [positiveQ.ne', positiveR.ne', positiveS.ne', positiveN.ne']

#print axioms switchedLongRamp_eq_physical
#print axioms switchedQuarticDensity_eq_physicalWeight

end

end UnifiedSievePilot
