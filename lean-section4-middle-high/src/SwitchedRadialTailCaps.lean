import SwitchedRadialLogTicks
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace UnifiedSievePilot

noncomputable def switchedRadialFiniteTailHeight (x : ℝ) : ℕ :=
  if x < 9234 then 265244374700000 else
  if x < 18468 then 263849468000000 else
  if x < 36936 then 263068100100000 else
  if x < 147744 then 262559499700000 else
  if x < 590976 then 262007129500000 else 261792000100000

open Real

noncomputable def switchedRadialAnalyticHeight (x : ℝ) : ℝ :=
  0.26157 + max (2 / (sqrt x * log x)) 0.000222

private def switchedRadialSqrtTicks (n : ℕ) : ℕ :=
  (n * switchedRadialTick ^ 2).sqrt

private theorem switchedRadialSqrtTicks_sound (n : ℕ) :
    (switchedRadialSqrtTicks n : ℝ) / switchedRadialTick ≤ sqrt (n : ℝ) := by
  have denominator : (0 : ℝ) < switchedRadialTick := by norm_num [switchedRadialTick]
  have squared : (switchedRadialSqrtTicks n : ℝ) ^ 2 ≤ (n : ℝ) * (switchedRadialTick : ℝ) ^ 2 := by
    have actual : switchedRadialSqrtTicks n ^ 2 ≤ n * switchedRadialTick ^ 2 := by
      unfold switchedRadialSqrtTicks
      simpa only [pow_two] using Nat.sqrt_le (n * (switchedRadialTick * switchedRadialTick))
    exact_mod_cast actual
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos denominator 2)).mpr squared

private theorem switchedRadialAnalyticHeight_le_of_integer {n ticks : ℕ}
    (large : 1 < n) {x : ℝ} (within : (n : ℝ) ≤ x)
    (tailFloor : 261792000000000 ≤ ticks)
    (integerCheck :
      2 * switchedRadialTick ^ 3 ≤
        (ticks - 261570000000000) * switchedRadialSqrtTicks n * switchedRadialLogTicks n 1) :
    switchedRadialAnalyticHeight x ≤ (ticks : ℝ) / switchedRadialTick := by
  let den : ℝ := switchedRadialTick
  have denPositive : 0 < den := by norm_num [den, switchedRadialTick]
  have base : (261570000000000 : ℕ) ≤ ticks := by omega
  have oneLt : (1 : ℝ) < n := by exact_mod_cast large
  have xOneLt := oneLt.trans_le within
  have xPositive := zero_lt_one.trans xOneLt
  have nPositive := zero_lt_one.trans oneLt
  have logPositive := log_pos xOneLt
  have rootPositive := sqrt_pos.mpr xPositive
  have logBound := switchedRadialLogTicks_sound (numerator := n) (denominator := 1)
    (by decide) large.le
  norm_num only [Nat.cast_one, div_one] at logBound
  have logUpper : (switchedRadialLogTicks n 1 : ℝ) / den ≤ log x :=
    logBound.trans (log_le_log nPositive within)
  have rootUpper : (switchedRadialSqrtTicks n : ℝ) / den ≤ sqrt x :=
    (switchedRadialSqrtTicks_sound n).trans (sqrt_le_sqrt within)
  have productUpper :
      ((switchedRadialSqrtTicks n : ℝ) / den) * ((switchedRadialLogTicks n 1 : ℝ) / den) ≤
        sqrt x * log x :=
    mul_le_mul rootUpper logUpper (by positivity) rootPositive.le
  have integerReal : 2 * den ^ 3 ≤
      ((ticks : ℝ) - 261570000000000) * switchedRadialSqrtTicks n * switchedRadialLogTicks n 1 := by
    unfold den
    have castActual :
        ((2 * switchedRadialTick ^ 3 : ℕ) : ℝ) ≤
          (((ticks - 261570000000000) * switchedRadialSqrtTicks n * switchedRadialLogTicks n 1 : ℕ) : ℝ) := by
      exact_mod_cast integerCheck
    push_cast [Nat.cast_sub base] at castActual
    exact castActual
  have coefficient : (0 : ℝ) ≤ ((ticks : ℝ) - 261570000000000) / den :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast base)) denPositive.le
  have lower :
      (2 : ℝ) ≤ (((ticks : ℝ) - 261570000000000) / den) *
        (((switchedRadialSqrtTicks n : ℝ) / den) * ((switchedRadialLogTicks n 1 : ℝ) / den)) := by
    have rewrite : (((ticks : ℝ) - 261570000000000) / den) *
        (((switchedRadialSqrtTicks n : ℝ) / den) * ((switchedRadialLogTicks n 1 : ℝ) / den)) =
        (((ticks : ℝ) - 261570000000000) * switchedRadialSqrtTicks n *
          switchedRadialLogTicks n 1) / den ^ 3 := by ring
    rw [rewrite]
    exact (le_div_iff₀ (pow_pos denPositive 3)).mpr integerReal
  have fraction :
      (2 : ℝ) / (sqrt x * log x) ≤ ((ticks : ℝ) - 261570000000000) / den :=
    (div_le_iff₀ (mul_pos rootPositive logPositive)).mpr
      (lower.trans (mul_le_mul_of_nonneg_left productUpper coefficient))
  have tailFloorReal : (261792000000000 : ℝ) ≤ ticks := by exact_mod_cast tailFloor
  have constantFraction :
      (0.000222 : ℝ) ≤ ((ticks : ℝ) - 261570000000000) / den := by
    apply (le_div_iff₀ denPositive).mpr
    norm_num [den, switchedRadialTick]
    linarith only [tailFloorReal]
  have finalBound := max_le fraction constantFraction
  unfold switchedRadialAnalyticHeight
  change 0.26157 + max (2 / (sqrt x * log x)) 0.000222 ≤ (ticks : ℝ) / den
  calc
    _ ≤ 0.26157 + ((ticks : ℝ) - 261570000000000) / den := add_le_add le_rfl finalBound
    _ = _ := by norm_num [den, switchedRadialTick] <;> ring

/-- The six integer checks cover the analytic component of the ten-node
radial staircase. A separate analytic estimate bounds the prime prefix by it. -/
theorem switchedRadialAnalyticHeight_pilot {x : ℝ} :
    (4617 ≤ x → switchedRadialAnalyticHeight x ≤ 0.2652443747) ∧
    (9234 ≤ x → switchedRadialAnalyticHeight x ≤ 0.2638494680) ∧
    (18468 ≤ x → switchedRadialAnalyticHeight x ≤ 0.2630681001) ∧
    (36936 ≤ x → switchedRadialAnalyticHeight x ≤ 0.2625594997) ∧
    (147744 ≤ x → switchedRadialAnalyticHeight x ≤ 0.2620071295) ∧
    (590976 ≤ x → switchedRadialAnalyticHeight x ≤ 0.2617920001) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro lower
  · have bound := switchedRadialAnalyticHeight_le_of_integer (n := 4617) (ticks := 265244374700000)
      (by decide) lower (by decide) (by decide +kernel)
    norm_num [switchedRadialTick] at bound ⊢
    exact bound
  · have bound := switchedRadialAnalyticHeight_le_of_integer (n := 9234) (ticks := 263849468000000)
      (by decide) lower (by decide) (by decide +kernel)
    norm_num [switchedRadialTick] at bound ⊢
    exact bound
  · have bound := switchedRadialAnalyticHeight_le_of_integer (n := 18468) (ticks := 263068100100000)
      (by decide) lower (by decide) (by decide +kernel)
    norm_num [switchedRadialTick] at bound ⊢
    exact bound
  · have bound := switchedRadialAnalyticHeight_le_of_integer (n := 36936) (ticks := 262559499700000)
      (by decide) lower (by decide) (by decide +kernel)
    norm_num [switchedRadialTick] at bound ⊢
    exact bound
  · have bound := switchedRadialAnalyticHeight_le_of_integer (n := 147744) (ticks := 262007129500000)
      (by decide) lower (by decide) (by decide +kernel)
    norm_num [switchedRadialTick] at bound ⊢
    exact bound
  · have bound := switchedRadialAnalyticHeight_le_of_integer (n := 590976) (ticks := 261792000100000)
      (by decide) lower (by decide) (by decide +kernel)
    norm_num [switchedRadialTick] at bound ⊢
    exact bound

#print axioms switchedRadialAnalyticHeight_pilot

end UnifiedSievePilot
