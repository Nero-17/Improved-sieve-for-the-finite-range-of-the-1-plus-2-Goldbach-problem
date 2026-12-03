import OrdinaryDirectedLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

namespace UnifiedSievePilot

open Finset

def switchedRadialTick : ℕ := 10 ^ 15

/-- Termwise rounding keeps the kernel calculation in natural numbers. -/
def switchedRadialLogStepTicks (numerator denominator : ℕ) : ℕ :=
  ∑ k ∈ range 12, (2 * switchedRadialTick * (numerator - denominator) ^ (2 * k + 1)) /
    ((2 * k + 1) * (numerator + denominator) ^ (2 * k + 1))

theorem switchedRadialLogStepTicks_le {numerator denominator : ℕ}
    (positive : 0 < denominator) (ordered : denominator ≤ numerator) :
    (switchedRadialLogStepTicks numerator denominator : ℝ) / switchedRadialTick ≤
      Real.log ((numerator : ℝ) / denominator) := by
  by_cases equal : numerator = denominator
  · subst numerator
    simp [switchedRadialLogStepTicks, show denominator ≠ 0 by omega]
  have certificate := (ordinaryRationalLogStep_sound positive ordered 12).1
  have scalePos : (0 : ℝ) < switchedRadialTick := by norm_num [switchedRadialTick]
  simp only [ordinaryRationalLogStep, ite_eq_right equal] at certificate
  push_cast at certificate
  refine le_trans ?_ certificate
  simp only [switchedRadialLogStepTicks, Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro k _
  let power := 2 * k + 1
  let up := 2 * switchedRadialTick * (numerator - denominator) ^ power
  let down := power * (numerator + denominator) ^ power
  have downPos : 0 < down := by unfold down power; positivity
  have downReal : 0 < (down : ℝ) := by exact_mod_cast downPos
  have product : ((up / down : ℕ) : ℝ) * (down : ℝ) ≤ up := by
    exact_mod_cast Nat.div_mul_le_self up down
  have division := (le_div_iff₀ downReal).mpr product
  have comparison := div_le_div_of_nonneg_right division scalePos.le
  change _ / _ ≤ (2 : ℝ) * (1 / _) *
    (((numerator : ℝ) - denominator) / ((numerator : ℝ) + denominator)) ^ power
  refine comparison.trans_eq ?_
  unfold up down
  push_cast [Nat.cast_sub ordered]
  change (2 * (switchedRadialTick : ℝ) * ((numerator : ℝ) - denominator) ^ power /
    ((power : ℝ) * ((numerator : ℝ) + denominator) ^ power)) / switchedRadialTick = _
  have realDen : 0 < (denominator : ℝ) := by exact_mod_cast positive
  have realPower : 0 < (power : ℝ) := by unfold power; positivity
  have realSum : 0 < (numerator : ℝ) + denominator := by positivity
  rw [div_pow]
  field_simp [scalePos.ne', realPower.ne', realSum.ne']
  push_cast [power]
  ring

def switchedRadialLogTicks (numerator denominator : ℕ) : ℕ :=
  let scale := (numerator / denominator).log2
  scale * switchedRadialLogStepTicks 2 1 +
    switchedRadialLogStepTicks numerator (denominator * 2 ^ scale)

theorem switchedRadialLogTicks_sound {numerator denominator : ℕ}
    (positive : 0 < denominator) (ordered : denominator ≤ numerator) :
    (switchedRadialLogTicks numerator denominator : ℝ) / switchedRadialTick ≤
      Real.log ((numerator : ℝ) / denominator) := by
  let scale := (numerator / denominator).log2
  have ratioPositive : 0 < numerator / denominator := (Nat.one_le_div_iff positive).mpr ordered
  have twoPow := Nat.log2_self_le (Nat.ne_of_gt ratioPositive)
  change 2 ^ scale ≤ numerator / denominator at twoPow
  have reduced := (Nat.le_div_iff_mul_le positive).mp twoPow
  rw [mul_comm] at reduced
  have denominatorScaled : 0 < denominator * 2 ^ scale := by positivity
  have boundTwo := switchedRadialLogStepTicks_le (numerator := 2) (denominator := 1) (by decide) (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, div_one] at boundTwo
  have remainder := switchedRadialLogStepTicks_le denominatorScaled reduced
  have integralPart := mul_le_mul_of_nonneg_left boundTwo (Nat.cast_nonneg (α := ℝ) scale)
  have rewriteLog :
      (scale : ℝ) * Real.log 2 + Real.log ((numerator : ℝ) / ((denominator * 2 ^ scale : ℕ) : ℝ)) =
        Real.log ((numerator : ℝ) / denominator) := by
    have denReal : (0 : ℝ) < denominator := by exact_mod_cast positive
    have numReal : (0 : ℝ) < numerator := by exact_mod_cast positive.trans_le ordered
    push_cast
    rw [Real.log_div numReal.ne' (by positivity), Real.log_mul denReal.ne' (by positivity),
      Real.log_pow, Real.log_div numReal.ne' denReal.ne']
    ring
  rw [← rewriteLog]
  dsimp only [switchedRadialLogTicks]
  change (((scale * switchedRadialLogStepTicks 2 1 +
    switchedRadialLogStepTicks numerator (denominator * 2 ^ scale) : ℕ) : ℝ) /
    switchedRadialTick) ≤ _
  push_cast
  rw [add_div, mul_div_assoc]
  exact add_le_add integralPart (by push_cast at remainder; exact remainder)

/-- Double logarithm from two identical outward natural-number enclosures. -/
def switchedRadialLogLogTicks (p : ℕ) : ℕ :=
  switchedRadialLogTicks (switchedRadialLogTicks p 1) switchedRadialTick

theorem switchedRadialLogLogTicks_sound {p : ℕ} (positive : 1 ≤ p)
    (innerLarge : switchedRadialTick ≤ switchedRadialLogTicks p 1) :
    (switchedRadialLogLogTicks p : ℝ) / switchedRadialTick ≤ Real.log (Real.log (p : ℝ)) := by
  have scaleNat : 0 < switchedRadialTick := by norm_num [switchedRadialTick]
  have inner := switchedRadialLogTicks_sound (numerator := p) (denominator := 1) (by decide) positive
  norm_num only [Nat.cast_one, div_one] at inner
  have innerPos : 0 < ((switchedRadialLogTicks p 1 : ℕ) : ℝ) / switchedRadialTick := by
    exact div_pos (Nat.cast_pos.mpr (scaleNat.trans_le innerLarge)) (Nat.cast_pos.mpr scaleNat)
  exact (switchedRadialLogTicks_sound scaleNat innerLarge).trans (Real.log_le_log innerPos inner)

#print axioms switchedRadialLogLogTicks_sound

end UnifiedSievePilot
