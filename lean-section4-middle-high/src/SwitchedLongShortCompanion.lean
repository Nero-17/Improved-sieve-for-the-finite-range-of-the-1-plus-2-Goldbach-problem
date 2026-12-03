import SwitchedLongCaps
import SwitchedRadialShortSum

namespace UnifiedSievePilot

open Real Set Finset MeasureTheory
open scoped NNReal Classical

noncomputable section

/-- Frozen logarithmic mass available to the second long column above the lower gate. -/
def switchedLongCompanion (u : ℝ) : ℝ :=
  log (max ((31 / 96) * (46.67 : ℝ)) ((1 - 31 / 96) * 46.67 - u) / ((31 / 96) * 46.67))

theorem switchedLongCompanion_continuous : Continuous switchedLongCompanion := by
  unfold switchedLongCompanion
  apply Continuous.log (by fun_prop)
  intro u
  exact (div_pos ((show (0 : ℝ) < (31 / 96) * 46.67 by norm_num).trans_le (le_max_left _ _))
    (by norm_num)).ne'

theorem switchedLongCompanion_antitone : Antitone switchedLongCompanion := by
  intro x y order
  unfold switchedLongCompanion
  apply Real.log_le_log
    (div_pos ((show (0 : ℝ) < (31 / 96) * 46.67 by norm_num).trans_le (le_max_left _ _))
      (by norm_num))
  exact div_le_div_of_nonneg_right (max_le_max le_rfl (sub_le_sub_left order _)) (by norm_num)

theorem switchedLongCompanion_nonnegative (u : ℝ) : 0 ≤ switchedLongCompanion u := by
  unfold switchedLongCompanion
  exact Real.log_nonneg ((le_div_iff₀ (by norm_num)).mpr (by simpa using le_max_left _ _))

private theorem switchedLongCompanion_start :
    switchedLongCompanion switchedRadialShortStart =
      log (((1 - 31 / 96) * (46.67 : ℝ) - (3 / 32) * 46.43) / ((31 / 96) * 46.67)) := by
  unfold switchedLongCompanion switchedRadialShortStart
  rw [max_eq_right (by norm_num)]

private theorem switchedLongCompanion_le_tangent {u : ℝ} (below : u ≤ switchedRadialShortEnd) :
    switchedLongCompanion u ≤
      log (((1 - 31 / 96) * (46.67 : ℝ) - 9) / ((31 / 96) * 46.67)) +
      (9 - u) / ((1 - 31 / 96) * 46.67 - 9) := by
  have lowerGate : (31 / 96) * (46.67 : ℝ) ≤ (1 - 31 / 96) * 46.67 - u := by
    norm_num [switchedRadialShortEnd] at below ⊢
    linarith only [below]
  let center : ℝ := (1 - 31 / 96) * 46.67
  let gate : ℝ := (31 / 96) * 46.67
  have base : 0 < center - 9 := by norm_num [center]
  have gatePos : 0 < gate := by norm_num [gate]
  have top : 0 < center - u := gatePos.trans_le lowerGate
  have tangent := Real.log_le_sub_one_of_pos (div_pos top base)
  rw [Real.log_div top.ne' base.ne'] at tangent
  unfold switchedLongCompanion
  rw [max_eq_right lowerGate]
  change log ((center - u) / gate) ≤ log ((center - 9) / gate) + (9 - u) / (center - 9)
  rw [Real.log_div top.ne' gatePos.ne', Real.log_div base.ne' gatePos.ne']
  rw [show (center - u) / (center - 9) - 1 = (9 - u) / (center - 9) by
    field_simp [base.ne']; ring] at tangent
  linarith only [tangent]

theorem switchedPilot_longShortMass_le
    (finiteTail : ∀ x : ℝ, 4617 ≤ x → x < 15100000 →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
        (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick) :
    (∑ q ∈ switchedRadialShortIndices.filter
      (fun q : ℕ => log (q : ℝ) ∈ Icc switchedRadialShortStart switchedRadialShortEnd),
      (1 : ℝ) / q) ≤ 1.345 := by
  have ordered : switchedRadialShortStart ≤ switchedRadialShortEnd := by
    norm_num [switchedRadialShortStart, switchedRadialShortEnd]
  have actual := radialShort_primePrefix_eq (t := switchedRadialShortEnd) ⟨ordered, le_rfl⟩
  have comparison := switchedRadial_shortMass_le_of_tailWindows finiteTail ⟨ordered, le_rfl⟩
  have logarithm :
      log (switchedRadialShortEnd / switchedRadialShortStart) ≤ 1.334292 := by
    convert switchedPilot_longShortMassLog using 1 <;> norm_num [switchedRadialShortStart, switchedRadialShortEnd]
  rw [← actual] at comparison
  exact comparison.trans (by linarith only [logarithm])

theorem switchedPilot_longShortCompanion_le
    (finiteTail : ∀ x : ℝ, 4617 ≤ x → x < 15100000 →
      switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
        (switchedRadialFiniteTailHeight x : ℝ) / switchedRadialTick) :
    (∑ q ∈ switchedRadialShortIndices.filter
      (fun q : ℕ => log (q : ℝ) ∈ Icc switchedRadialShortStart switchedRadialShortEnd),
      (1 : ℝ) / q * switchedLongCompanion (log (q : ℝ))) ≤ 0.53956 := by
  have positive : 0 < switchedRadialShortStart := by norm_num [switchedRadialShortStart]
  have ordered : switchedRadialShortStart ≤ switchedRadialShortEnd := by
    norm_num [switchedRadialShortStart, switchedRadialShortEnd]
  have comparison := radial_signed_abel_of_prefix
    switchedRadialShortIndices (∅ : Finset Unit)
    (fun q : ℕ => log (q : ℝ)) (fun _ => 0) (fun q => 1 / (q : ℝ≥0)) (fun _ => 0)
    (0.010681 : ℝ≥0) (kernel := switchedLongCompanion) (height := switchedLongCompanion switchedRadialShortStart)
    positive ordered switchedLongCompanion_continuous (switchedLongCompanion_nonnegative _)
    (switchedLongCompanion_antitone.antitoneOn _)
    (fun u _ => switchedLongCompanion_nonnegative u) (fun _ member => switchedLongCompanion_antitone member.1)
  have prefixBound (t : ℝ) (within : t ∈ Icc switchedRadialShortStart switchedRadialShortEnd) :
      (∑ q ∈ switchedRadialShortIndices.filter (fun q : ℕ => log (q : ℝ) ∈ Icc switchedRadialShortStart t),
        (1 : ℝ) / q) ≤ log t - log switchedRadialShortStart + 0.010681 := by
    have actual := radialShort_primePrefix_eq within
    have bound := switchedRadial_shortMass_le_of_tailWindows finiteTail within
    rw [← actual, Real.log_div (positive.trans_le within.1).ne' positive.ne'] at bound
    exact bound
  have abel := comparison (fun t within => by simpa using prefixBound t within)
  simp only [Finset.filter_empty, Finset.sum_empty, sub_zero, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_natCast, NNReal.coe_ofScientific] at abel
  apply abel.trans
  let center : ℝ := (1 - 31 / 96) * 46.67
  let gate : ℝ := (31 / 96) * 46.67
  let intercept : ℝ := log ((center - 9) / gate)
  let slope : ℝ := 1 / (center - 9)
  have densityContinuous (f : ℝ → ℝ) (h : Continuous f) :
      ContinuousOn (fun u => f u / u) (Icc switchedRadialShortStart switchedRadialShortEnd) :=
    h.continuousOn.div continuous_id.continuousOn (fun _ within => (positive.trans_le within.1).ne')
  have intervalTangent :
      (∫ u in switchedRadialShortStart..switchedRadialShortEnd, switchedLongCompanion u / u) ≤
        ∫ u in switchedRadialShortStart..switchedRadialShortEnd, (intercept + (9 - u) * slope) / u := by
    have cont := densityContinuous (fun u => intercept + (9 - u) * slope) (by fun_prop)
    apply intervalIntegral.integral_mono_on ordered
      ((densityContinuous _ switchedLongCompanion_continuous).intervalIntegrable_of_Icc ordered)
      (cont.intervalIntegrable_of_Icc ordered)
    intro u within
    apply div_le_div_of_nonneg_right _ (positive.trans_le within.1).le
    simpa only [div_eq_mul_inv, slope, intercept, center, gate, one_mul] using
      switchedLongCompanion_le_tangent within.2
  have integralFormula :
      (∫ u in switchedRadialShortStart..switchedRadialShortEnd, (intercept + (9 - u) * slope) / u) =
      intercept * log (switchedRadialShortEnd / switchedRadialShortStart) +
        (9 * log (switchedRadialShortEnd / switchedRadialShortStart) -
          (switchedRadialShortEnd - switchedRadialShortStart)) / (center - 9) := by
    have intervalAway : (0 : ℝ) ∉ Set.uIcc switchedRadialShortStart switchedRadialShortEnd := by
      rw [uIcc_of_le ordered]
      exact fun member => (not_le_of_gt positive) member.1
    have reciprocalIntegrable : IntervalIntegrable (fun u : ℝ => u⁻¹) volume
      switchedRadialShortStart switchedRadialShortEnd :=
      (continuousOn_id.inv₀ (fun u within => ne_of_mem_of_not_mem within intervalAway)).intervalIntegrable
    rw [intervalIntegral.integral_congr (g := fun u => (intercept + 9 * slope) * u⁻¹ - slope)
      (fun u within => by
        have nz := ne_of_mem_of_not_mem within intervalAway
        field_simp [nz]
        ring),
      intervalIntegral.integral_sub (reciprocalIntegrable.const_mul _) (intervalIntegrable_const),
      intervalIntegral.integral_const_mul, integral_inv intervalAway, intervalIntegral.integral_const,
      smul_eq_mul]
    dsimp [slope]
    ring
  have result := add_le_add (intervalTangent.trans_eq integralFormula)
    (le_refl ((0.010681 : ℝ) * switchedLongCompanion switchedRadialShortStart))
  rw [switchedLongCompanion_start] at result ⊢
  apply result.trans
  convert switchedPilot_longCompanionTangentCap using 1 <;>
    norm_num [center, gate, intercept, switchedRadialShortStart, switchedRadialShortEnd] <;> ring

#print axioms switchedPilot_longShortMass_le
#print axioms switchedPilot_longShortCompanion_le

end

end UnifiedSievePilot
