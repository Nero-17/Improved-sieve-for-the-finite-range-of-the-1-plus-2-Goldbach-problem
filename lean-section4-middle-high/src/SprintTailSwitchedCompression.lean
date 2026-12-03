import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import OrdinaryDirectedExp

namespace UnifiedSievePilot

/-- At the tail threshold the intermediate frequency term fits entirely in
the slack between the old and final slow-frequency coefficients. -/
theorem sprintTailSwitchedCompression {length : ℝ} (lengthGe280 : 280 ≤ length) :
    0.004441 / Real.exp (0.0141 * (length - 90)) +
      0.002683 / Real.exp (0.0831 * (length - 90)) +
      0.002383 / Real.exp (0.105 * (length - 90)) ≤
    0.004671 / Real.exp (0.0141 * (length - 90)) +
      0.005212 / Real.exp (0.105 * (length - 90)) := by
  have gapNonneg : 0 ≤ 0.069 * (length - 90) := by linarith
  have series := Real.sum_le_exp_of_nonneg gapNonneg 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have gapPrice : (0.002683 : ℝ) ≤ 0.000230 * Real.exp (0.069 * (length - 90)) := by
    linarith only [series, lengthGe280]
  have exponent : 0.0831 * (length - 90) =
      0.0141 * (length - 90) + 0.069 * (length - 90) := by ring
  have intermediate : 0.002683 / Real.exp (0.0831 * (length - 90)) ≤
      0.000230 / Real.exp (0.0141 * (length - 90)) := by
    apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2
    rw [exponent, Real.exp_add]
    calc
      _ ≤ (0.000230 * Real.exp (0.069 * (length - 90))) *
          Real.exp (0.0141 * (length - 90)) :=
        mul_le_mul_of_nonneg_right gapPrice (Real.exp_pos _).le
      _ = _ := by ring
  have fast : (0.002383 : ℝ) / Real.exp (0.105 * (length - 90)) ≤
      0.005212 / Real.exp (0.105 * (length - 90)) :=
    div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  calc
    _ ≤ 0.004441 / Real.exp (0.0141 * (length - 90)) +
          0.000230 / Real.exp (0.0141 * (length - 90)) +
          0.005212 / Real.exp (0.105 * (length - 90)) :=
      add_le_add (add_le_add (le_refl _) intermediate) fast
    _ = _ := by ring

#print axioms sprintTailSwitchedCompression

private theorem sprintSwitchedLowerExp : (1 / 0.3555 : ℝ) ≤ Real.exp 1.035 := by
  have enclosure := ordinaryRationalExp_sound (argument := (1.035 : ℚ))
    (scale := 2) (terms := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lower := enclosure.1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower ⊢
  linarith only [lower]

private theorem sprintSwitchedUpperExp : Real.exp 0.3285 ≤ (1.389 : ℝ) := by
  have enclosure := ordinaryRationalExp_sound (argument := (0.3285 : ℚ))
    (scale := 1) (terms := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have upper := enclosure.2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at upper ⊢
  linarith only [upper]

/-- The audited chord at offset 15 compresses the three frequency terms,
with the same two coefficients on the central and tail ranges. -/
theorem sprintSwitchedCompression (offset : ℝ) :
    0.004441 * Real.exp (-(0.0141 * offset)) +
      0.002683 * Real.exp (-(0.0831 * offset)) +
      0.002383 * Real.exp (-(0.105 * offset)) ≤
    0.004671 * Real.exp (-(0.0141 * offset)) +
      0.005212 * Real.exp (-(0.105 * offset)) := by
  let slowWeight : ℝ := (0.105 - 0.0831) / (0.105 - 0.0141)
  have chord := convexOn_exp.2
    (Set.mem_univ (-(0.0141 * (offset - 15))))
    (Set.mem_univ (-(0.105 * (offset - 15))))
    (show 0 ≤ slowWeight by norm_num [slowWeight])
    (show 0 ≤ 1 - slowWeight by norm_num [slowWeight])
    (show slowWeight + (1 - slowWeight) = 1 by ring)
  simp only [smul_eq_mul] at chord
  have weighted : slowWeight * -(0.0141 * (offset - 15)) +
      (1 - slowWeight) * -(0.105 * (offset - 15)) = -(0.0831 * (offset - 15)) := by
    unfold slowWeight
    ring
  rw [weighted] at chord
  have combine := mul_le_mul_of_nonneg_left chord
    (show 0 ≤ 0.002683 * Real.exp (-(0.0831 * 15 : ℝ)) by positivity)
  have shifted (rate : ℝ) : Real.exp (-(rate * (offset - 15))) =
      Real.exp (-(rate * offset)) * Real.exp (rate * 15) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [shifted (0.0831 : ℝ), shifted (0.0141 : ℝ), shifted (0.105 : ℝ)] at combine
  have slowExp : Real.exp (-1.035) ≤ (0.3555 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have scaled := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.3555)).1 sprintSwitchedLowerExp
    linarith only [scaled]
  have slow : 0.002683 * slowWeight * Real.exp (-1.035) ≤ (0.000230 : ℝ) :=
    (mul_le_mul_of_nonneg_left slowExp (by norm_num [slowWeight])).trans (by norm_num [slowWeight])
  have fast : 0.002683 * (1 - slowWeight) * Real.exp 0.3285 ≤ (0.002829 : ℝ) :=
    (mul_le_mul_of_nonneg_left sprintSwitchedUpperExp (by norm_num [slowWeight])).trans
      (by norm_num [slowWeight])
  have firstShift : Real.exp (-(0.0831 * 15 : ℝ)) * Real.exp (0.0141 * 15) =
      Real.exp (-1.035) := by rw [← Real.exp_add]; norm_num
  have secondShift : Real.exp (-(0.0831 * 15 : ℝ)) * Real.exp (0.105 * 15) =
      Real.exp 0.3285 := by rw [← Real.exp_add]; norm_num
  have originalShift : Real.exp (-(0.0831 * 15 : ℝ)) * Real.exp (0.0831 * 15) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have exactCombine : 0.002683 * Real.exp (-(0.0831 * offset)) ≤
      (0.002683 * slowWeight * Real.exp (-1.035)) * Real.exp (-(0.0141 * offset)) +
      (0.002683 * (1 - slowWeight) * Real.exp 0.3285) * Real.exp (-(0.105 * offset)) := by
    rw [← firstShift, ← secondShift]
    calc
      _ = (0.002683 * Real.exp (-(0.0831 * 15 : ℝ))) *
          (Real.exp (-(0.0831 * offset)) * Real.exp (0.0831 * 15)) := by
        rw [show (0.002683 * Real.exp (-(0.0831 * 15 : ℝ))) *
          (Real.exp (-(0.0831 * offset)) * Real.exp (0.0831 * 15)) =
          (0.002683 * Real.exp (-(0.0831 * offset))) *
            (Real.exp (-(0.0831 * 15 : ℝ)) * Real.exp (0.0831 * 15)) by ring,
          originalShift, mul_one]
      _ ≤ _ := combine.trans_eq (by ring)
  have bounded := exactCombine.trans <| add_le_add
    (mul_le_mul_of_nonneg_right slow (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right fast (Real.exp_pos _).le)
  linarith only [bounded]

#print axioms sprintSwitchedCompression

end UnifiedSievePilot
