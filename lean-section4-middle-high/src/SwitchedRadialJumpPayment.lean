import SwitchedRadialKernel
import SwitchedSpectralConstants
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Real Set MeasureTheory

noncomputable section

def switchedRadialBase (v : ℝ) : ℝ := exp (-2 * v) - exp (-3 * v)

def switchedRadialQuartic (length v : ℝ) : ℝ :=
  switchedRadialBase v *
    (1 - (exp (-v) + exp (-2 * v) / 2 + exp (-3 * v) / 3 + exp (-4 * v) / 4) / length)

def switchedSharp79Kernel (v : ℝ) : ℝ :=
  (3 / 2 : ℝ) * switchedLongGateDensity (29 / 32 - v / 46.67) (65 / 192) (65 / 192)

theorem switchedRadialQuartic_lower {length v : ℝ}
    (positive : 0 < length) (nonnegV : 0 ≤ v) :
    (1 - (25 / 12 : ℝ) / length) * switchedRadialBase v ≤ switchedRadialQuartic length v := by
  have baseNonnegative : 0 ≤ switchedRadialBase v := by
    apply sub_nonneg.mpr
    exact exp_le_exp.mpr (by linarith)
  have quadrature : exp (-v) + exp (-2 * v) / 2 + exp (-3 * v) / 3 + exp (-4 * v) / 4 ≤
      (25 / 12 : ℝ) := by
    have h₁ : exp (-v) ≤ 1 := (exp_le_one_iff.mpr (by linarith))
    have h₂ : exp (-2 * v) ≤ 1 := (exp_le_one_iff.mpr (by linarith))
    have h₃ : exp (-3 * v) ≤ 1 := (exp_le_one_iff.mpr (by linarith))
    have h₄ : exp (-4 * v) ≤ 1 := (exp_le_one_iff.mpr (by linarith))
    linarith
  unfold switchedRadialQuartic
  rw [mul_comm _ (switchedRadialBase v)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right quadrature positive.le) _) baseNonnegative

private theorem switchedSharp79Kernel_eq {v : ℝ} (within : v ∈ Icc 0 3) :
    switchedSharp79Kernel v = 3 * log ((29 / 32 - v / 46.67 - 65 / 192) / (65 / 192)) /
      (29 / 32 - v / 46.67) := by
  have interior : (65 / 192 : ℝ) + 65 / 192 < 29 / 32 - v / 46.67 := by
    have frac : v / (46.67 : ℝ) ≤ 3 / 46.67 :=
      div_le_div_of_nonneg_right within.2 (by norm_num)
    norm_num at frac ⊢
    linarith
  have ratioPositive : 0 < ((29 / 32 : ℝ) - v / 46.67 - 65 / 192) / (65 / 192) :=
    div_pos (by linarith) (by norm_num)
  unfold switchedSharp79Kernel switchedLongGateDensity
  rw [ite_eq_left interior, ← div_mul_div_comm, log_mul ratioPositive.ne' ratioPositive.ne']
  ring

private theorem switchedSharp79Kernel_one : (1.62 : ℝ) ≤ switchedSharp79Kernel 1 := by
  have lower := (ordinaryRationalLogStep_sound (numerator := 489503) (denominator := 303355)
    (by decide) (by decide) 5).1
  have tick : (0.478 : ℚ) ≤ (ordinaryRationalLogStep 489503 303355 5).1 := by
    norm_num [ordinaryRationalLogStep, Finset.sum_range_succ]
  have realTick := (Rat.cast_le (K := ℝ)).mpr tick
  norm_num only [Nat.cast_ofNat] at lower
  rw [switchedSharp79Kernel_eq (by norm_num : (1 : ℝ) ∈ Icc 0 3)]
  have ratio : (29 / 32 : ℝ) - 1 / 46.67 - 65 / 192 = (489503 / 303355) * (65 / 192) := by norm_num
  rw [ratio, mul_div_cancel_right₀ _ (by norm_num : (65 / 192 : ℝ) ≠ 0)]
  norm_num at realTick lower ⊢
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 132143 / 149344)).mpr
  linarith only [realTick, lower]

private theorem switchedSharp79Kernel_three : (1.41 : ℝ) ≤ switchedSharp79Kernel 3 := by
  have lower := (ordinaryRationalLogStep_sound (numerator := 451103) (denominator := 303355)
    (by decide) (by decide) 5).1
  have tick : (0.396 : ℚ) ≤ (ordinaryRationalLogStep 451103 303355 5).1 := by
    norm_num [ordinaryRationalLogStep, Finset.sum_range_succ]
  have realTick := (Rat.cast_le (K := ℝ)).mpr tick
  norm_num only [Nat.cast_ofNat] at lower
  rw [switchedSharp79Kernel_eq (by norm_num : (3 : ℝ) ∈ Icc 0 3)]
  have ratio : (29 / 32 : ℝ) - 3 / 46.67 - 65 / 192 = (451103 / 303355) * (65 / 192) := by norm_num
  rw [ratio, mul_div_cancel_right₀ _ (by norm_num : (65 / 192 : ℝ) ≠ 0)]
  norm_num at realTick lower ⊢
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 125743 / 149344)).mpr
  linarith only [realTick, lower]

private theorem switchedSharp79Kernel_anti : AntitoneOn switchedSharp79Kernel (Icc 0 3) := by
  intro v hv w hw ordered
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have order : (29 / 32 : ℝ) - w / 46.67 ≤ 29 / 32 - v / 46.67 :=
    sub_le_sub_left (div_le_div_of_nonneg_right ordered (by norm_num)) _
  have bound : (29 / 32 : ℝ) - v / 46.67 ≤ 1 - 3 / 32 := by
    have nonneg : 0 ≤ v / (46.67 : ℝ) := div_nonneg hv.1 (by norm_num)
    linarith
  exact switchedLongGateDensity_mono_total (by norm_num) (by norm_num)
    order bound

private def switchedRadialBasePrimitive (v : ℝ) : ℝ :=
  -(exp (-2 * v) / 2) + exp (-3 * v) / 3

private theorem switchedRadialBase_integral {a b : ℝ} (ordered : a ≤ b) :
    (∫ v in a..b, switchedRadialBase v) =
      switchedRadialBasePrimitive b - switchedRadialBasePrimitive a := by
  have derivative (v : ℝ) : HasDerivAt switchedRadialBasePrimitive (switchedRadialBase v) v := by
    have first : HasDerivAt (fun x => -(exp (-2 * x) / 2)) (exp (-2 * v)) v := by
      convert ((((hasDerivAt_id' v).const_mul (-2 : ℝ)).exp.div_const 2).neg) using 1 <;> ring
    have second : HasDerivAt (fun x => exp (-3 * x) / 3) (-exp (-3 * v)) v := by
      convert ((((hasDerivAt_id' v).const_mul (-3 : ℝ)).exp.div_const 3)) using 1 <;> ring
    change HasDerivAt (fun x => -(exp (-2 * x) / 2) + exp (-3 * x) / 3)
      (exp (-2 * v) - exp (-3 * v)) v
    exact first.fun_add second
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    (fun v _ => (derivative v).continuousAt.continuousWithinAt) (fun v _ => derivative v)
  apply Continuous.intervalIntegrable
  unfold switchedRadialBase
  fun_prop

private theorem switchedRadialBase_masses :
    (0.11559 : ℝ) ≤ (∫ v in (0 : ℝ)..1, switchedRadialBase v) ∧
    (0.04987 : ℝ) ≤ (∫ v in (1 : ℝ)..3, switchedRadialBase v) := by
  have expTwo := switchedSpectralNegativeExp_interval
    (x := 2) (lower := 0.135335) (upper := 0.135336)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have expThree := switchedSpectralNegativeExp_interval
    (x := 3) (lower := 0.049787) (upper := 0.049788)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have expSix := switchedSpectralNegativeExp_interval
    (x := 6) (lower := 0.002478) (upper := 0.002479)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have expNine := switchedSpectralNegativeExp_interval
    (x := 9) (lower := 0.000123) (upper := 0.000124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [switchedRadialBase_integral (by norm_num : (0 : ℝ) ≤ 1),
    switchedRadialBase_integral (by norm_num : (1 : ℝ) ≤ 3)]
  norm_num [switchedRadialBasePrimitive] at *
  constructor <;> linarith [expTwo.1, expTwo.2, expThree.1, expThree.2, expSix.2, expNine.1]

theorem switchedRadialBase_mass_upper {endTime : ℝ} (nonnegative : 0 ≤ endTime) :
    (∫ v in (0 : ℝ)..endTime, switchedRadialBase v) ≤ (1 / 6 : ℝ) := by
  rw [switchedRadialBase_integral nonnegative]
  unfold switchedRadialBasePrimitive
  have ordered : exp (-3 * endTime) ≤ exp (-2 * endTime) := exp_le_exp.mpr (by linarith)
  simp only [mul_zero, exp_zero]
  linarith only [ordered, (exp_pos (-2 * endTime)).le]

/-- The sharp long-gate contribution on only the first three radial units
already pays for the sole cutoff prime. -/
theorem switched79_unit_payment :
    (0.2429 : ℝ) ≤ (78 / 79) *
      (∫ v in (0 : ℝ)..3, switchedRadialQuartic 46.67 v * switchedSharp79Kernel v) := by
  let bound : ℝ := 1 - (25 / 12 : ℝ) / 46.67
  have boundNonnegative : 0 ≤ bound := by norm_num [bound]
  have regular : Continuous (fun v => switchedRadialQuartic 46.67 v * switchedSharp79Kernel v) := by
    have kernel := switchedLongGateDensity_continuous
      (by norm_num : (0 : ℝ) < 65 / 192) (by norm_num : (0 : ℝ) < 65 / 192)
    unfold switchedSharp79Kernel switchedRadialQuartic switchedRadialBase
    fun_prop
  have lowerMass {a b h : ℝ} (nonnegativeH : 0 ≤ h) (ordered : a ≤ b)
      (endpoints : Icc a b ⊆ Icc 0 3) (atRight : h ≤ switchedSharp79Kernel b) :
      bound * h * (∫ v in a..b, switchedRadialBase v) ≤
        (∫ v in a..b, switchedRadialQuartic 46.67 v * switchedSharp79Kernel v) := by
    have baseContinuous : Continuous (fun v => bound * h * switchedRadialBase v) := by
      unfold switchedRadialBase
      fun_prop
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ordered (baseContinuous.intervalIntegrable _ _)
      (regular.intervalIntegrable _ _)
    intro v hv
    have vInside := endpoints hv
    have bInside := endpoints (show b ∈ Icc a b from ⟨ordered, le_rfl⟩)
    have price := atRight.trans (switchedSharp79Kernel_anti vInside bInside hv.2)
    have baseNonnegative : 0 ≤ switchedRadialBase v :=
      sub_nonneg.mpr (exp_le_exp.mpr (by linarith [vInside.1]))
    have quartic : bound * switchedRadialBase v ≤ switchedRadialQuartic 46.67 v :=
      switchedRadialQuartic_lower (by norm_num) vInside.1
    calc
      _ = (bound * switchedRadialBase v) * h := by ring
      _ ≤ switchedRadialQuartic 46.67 v * h := mul_le_mul_of_nonneg_right quartic nonnegativeH
      _ ≤ _ := mul_le_mul_of_nonneg_left price ((mul_nonneg boundNonnegative baseNonnegative).trans quartic)
  have first := lowerMass (h := 1.62) (a := 0) (b := 1) (by norm_num) (by norm_num)
    (fun _ member => ⟨member.1, member.2.trans (by norm_num)⟩) switchedSharp79Kernel_one
  have second := lowerMass (h := 1.41) (a := 1) (b := 3) (by norm_num) (by norm_num)
    (fun _ member => ⟨(by norm_num : (0 : ℝ) ≤ 1).trans member.1, member.2⟩)
    switchedSharp79Kernel_three
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (regular.intervalIntegrable 0 1) (regular.intervalIntegrable 1 3)]
  have firstPaid := mul_le_mul_of_nonneg_left switchedRadialBase_masses.1
    (mul_nonneg boundNonnegative (by norm_num : (0 : ℝ) ≤ 1.62))
  have secondPaid := mul_le_mul_of_nonneg_left switchedRadialBase_masses.2
    (mul_nonneg boundNonnegative (by norm_num : (0 : ℝ) ≤ 1.41))
  have total := mul_le_mul_of_nonneg_left (add_le_add (firstPaid.trans first) (secondPaid.trans second))
    (by norm_num : (0 : ℝ) ≤ 78 / 79)
  exact (by norm_num [bound] : (0.2429 : ℝ) ≤ (78 / 79) *
    (bound * 1.62 * 0.11559 + bound * 1.41 * 0.04987)).trans total

#print axioms switched79_unit_payment

end
end UnifiedSievePilot
