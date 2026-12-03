import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import OrdinaryDirectedExp

namespace UnifiedSievePilot

noncomputable section

def sprintSwitchedMertensAnchor : ℝ := 2 / ((3 / 32) * 90 * Real.exp (135 / 32))

def sprintSwitchedMertensShape (length : ℝ) : ℝ :=
  90 / (length * Real.exp ((3 / 64) * (length - 90)))

private theorem sprintSwitchedMertensAnchor_upper : sprintSwitchedMertensAnchor ≤ 0.00348849 := by
  have enclosure := ordinaryRationalExp_sound (argument := (135 / 32 : ℚ))
    (scale := 8) (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lower := enclosure.1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower
  unfold sprintSwitchedMertensAnchor
  apply (div_le_iff₀ (by positivity)).2
  linarith only [lower]

def sprintSwitchedRadialUncorrected (length : ℝ) : ℝ :=
  1.78108 * (3 / 32) * ((0.27629 * length - 1.345) / (0.2375 * length - 1.465))

/-- Isolate the radial calculation after the physical principal comparison.
The single remaining analytic input is the envelope of the Euler correction. -/
theorem sprintSwitchedRadialMajorant {length euler : ℝ} (lengthLower : 90 ≤ length)
    (eulerUpper : euler - 1 ≤ 0.002754 / Real.exp ((3 / 32) * (length - 90))) :
    sprintSwitchedRadialUncorrected length * euler /
        (1 - max (sprintSwitchedMertensAnchor * sprintSwitchedMertensShape length) 0.000222) ≤
      sprintSwitchedRadialUncorrected length / (1 - 0.000222) +
        0.000546 / Real.exp ((3 / 32) * (length - 90)) +
        0.000647 * sprintSwitchedMertensShape length := by
  have lengthPos : 0 < length := by linarith only [lengthLower]
  have denPos : 0 < 0.2375 * length - 1.465 := by linarith only [lengthLower]
  have shapeNonneg : 0 ≤ sprintSwitchedMertensShape length := by
    unfold sprintSwitchedMertensShape
    positivity
  have expGeOne : 1 ≤ Real.exp ((3 / 64) * (length - 90)) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 64) (sub_nonneg.mpr lengthLower))
  have shapeUpper : sprintSwitchedMertensShape length ≤ 1 := by
    unfold sprintSwitchedMertensShape
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [lengthLower, mul_le_mul_of_nonneg_left expGeOne lengthPos.le]
  let epsilon := max (sprintSwitchedMertensAnchor * sprintSwitchedMertensShape length) 0.000222
  have epsilonFixed : (0.000222 : ℝ) ≤ epsilon := le_max_right _ _
  have epsilonSlack : epsilon - 0.000222 ≤ (0.00348849 - 0.000222) *
      sprintSwitchedMertensShape length := by
    apply (sub_le_iff_le_add).2
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_right sprintSwitchedMertensAnchor_upper shapeNonneg,
        mul_le_mul_of_nonneg_left shapeUpper (by norm_num : (0 : ℝ) ≤ 0.000222)]
    · linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.00348849 - 0.000222) shapeNonneg]
  have epsilonUpper : epsilon ≤ 0.00348849 := by
    linarith only [epsilonSlack,
      mul_le_mul_of_nonneg_left shapeUpper (by norm_num : (0 : ℝ) ≤ 0.00348849 - 0.000222)]
  have epsilonDenPos : 0 < 1 - epsilon := by linarith only [epsilonUpper]
  have baseNonneg : 0 ≤ sprintSwitchedRadialUncorrected length := by
    unfold sprintSwitchedRadialUncorrected
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith only [lengthLower]) denPos.le)
  have baseUpper : sprintSwitchedRadialUncorrected length ≤ 0.197261 := by
    unfold sprintSwitchedRadialUncorrected
    rw [← mul_div_assoc]
    apply (div_le_iff₀ denPos).2
    linarith only [lengthLower]
  have correctedNonneg : 0 ≤ sprintSwitchedRadialUncorrected length / (1 - epsilon) :=
    div_nonneg baseNonneg epsilonDenPos.le
  have correctedUpper : sprintSwitchedRadialUncorrected length / (1 - epsilon) ≤ 0.197952 := by
    apply (div_le_iff₀ epsilonDenPos).2
    linarith only [baseUpper, epsilonUpper]
  have eulerCost := (mul_le_mul_of_nonneg_left eulerUpper correctedNonneg).trans
    (mul_le_mul_of_nonneg_right correctedUpper (show 0 ≤ 0.002754 /
      Real.exp ((3 / 32) * (length - 90)) by positivity))
  have eulerCost' : sprintSwitchedRadialUncorrected length / (1 - epsilon) * (euler - 1) ≤
      0.000546 / Real.exp ((3 / 32) * (length - 90)) := by
    refine eulerCost.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  have mertensCost := (mul_le_mul_of_nonneg_left epsilonSlack
    (div_nonneg correctedNonneg (by norm_num : (0 : ℝ) ≤ 1 - 0.000222))).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right correctedUpper (by norm_num : (0 : ℝ) ≤ 1 - 0.000222))
      (by positivity))
  have mertensCost' : sprintSwitchedRadialUncorrected length / (1 - epsilon) /
      (1 - 0.000222) * (epsilon - 0.000222) ≤ 0.000647 * sprintSwitchedMertensShape length := by
    refine mertensCost.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) shapeNonneg
  change sprintSwitchedRadialUncorrected length * euler / (1 - epsilon) ≤ _
  have split : sprintSwitchedRadialUncorrected length * euler / (1 - epsilon) =
      sprintSwitchedRadialUncorrected length / (1 - 0.000222) +
        sprintSwitchedRadialUncorrected length / (1 - epsilon) * (euler - 1) +
        sprintSwitchedRadialUncorrected length / (1 - epsilon) /
          (1 - 0.000222) * (epsilon - 0.000222) := by
    field_simp [epsilonDenPos.ne']
    <;> ring
  rw [split]
  linarith only [eulerCost', mertensCost']

/-- On the tail the fixed Mertens error dominates the exponentially
decaying low-argument estimate. -/
theorem sprintTailSwitched_mertensConstant {length : ℝ} (lengthLower : 280 ≤ length) :
    max (2 / (((3 / 32) * length) * Real.exp ((3 / 64) * length))) 0.000222 = 0.000222 := by
  have cutoff : (26.25 : ℝ) ≤ (3 / 32) * length := by linarith only [lengthLower]
  have anchor : (400 : ℝ) ≤ Real.exp 13.125 := by
    have series := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 13.125 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    linarith only [series]
  have exponential := anchor.trans (Real.exp_le_exp.mpr
    (show (13.125 : ℝ) ≤ (3 / 64) * length by linarith only [lengthLower]))
  have denominator : (26.25 : ℝ) * 400 ≤ ((3 / 32) * length) * Real.exp ((3 / 64) * length) :=
    mul_le_mul cutoff exponential (by norm_num) (by linarith only [cutoff])
  apply max_eq_right
  apply (div_le_iff₀ (show 0 < ((3 / 32) * length) * Real.exp ((3 / 64) * length) by
    linarith only [denominator])).2
  linarith only [denominator]

/-- The Euler correction decays faster than the variable Mertens correction.
This bounds both by the single radial discrepancy term in the manuscript. -/
theorem sprintSwitchedRadialCompression {length : ℝ} (lengthLower : 90 ≤ length) :
    0.000546 / Real.exp ((3 / 32) * (length - 90)) +
      (0.000647 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) ≤
    (0.001193 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) := by
  have lengthPos : 0 < length := by linarith
  have nonneg : 0 ≤ (3 / 64) * (length - 90) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr lengthLower)
  have series := Real.sum_le_exp_of_nonneg nonneg 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have lengthBound : length ≤ 90 * Real.exp ((3 / 64) * (length - 90)) := by
    linarith only [lengthLower, series]
  have euler : 0.000546 / Real.exp ((3 / 32) * (length - 90)) ≤
      (0.000546 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) := by
    apply (div_le_div_iff₀ (Real.exp_pos _) (mul_pos lengthPos (Real.exp_pos _))).2
    rw [show (3 / 32 : ℝ) * (length - 90) =
      (3 / 64 : ℝ) * (length - 90) + (3 / 64 : ℝ) * (length - 90) by ring, Real.exp_add]
    exact (show (0.000546 : ℝ) * (length * Real.exp ((3 / 64) * (length - 90))) ≤
        0.000546 * ((90 * Real.exp ((3 / 64) * (length - 90))) *
          Real.exp ((3 / 64) * (length - 90))) from
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lengthBound (Real.exp_pos _).le)
        (by norm_num)).trans_eq (by ring)
  calc
    _ ≤ (0.000546 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) +
          (0.000647 * 90) / (length * Real.exp ((3 / 64) * (length - 90))) :=
      add_le_add euler (le_refl _)
    _ = _ := by rw [← add_div]; norm_num

#print axioms sprintSwitchedRadialCompression
#print axioms sprintTailSwitched_mertensConstant
#print axioms sprintSwitchedRadialMajorant

end

end UnifiedSievePilot
