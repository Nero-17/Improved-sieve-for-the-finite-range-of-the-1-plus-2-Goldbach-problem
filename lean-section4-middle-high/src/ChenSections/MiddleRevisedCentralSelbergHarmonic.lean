import ChenSections.MiddleRevisedCentralSelbergG7Convolution
import ChenSections.EulerGamma
import ChenSections.LowerRowProofTrans
import Mathlib.NumberTheory.AbelSummation

namespace ChenSections.MiddleRevised

open Filter Finset MeasureTheory Real
open scoped Interval Topology

noncomputable section

private def residualIndicator (n : ℕ) : ℕ := if n.Coprime 210 then 1 else 0

private def residuesBelow (bound : ℕ) : ℕ := ∑ n ∈ range bound, residualIndicator n

/-- The closed real prefix count on the reduced residue classes modulo 210. -/
def upperSwitchSelbergCoprimeCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, if n.Coprime 210 then 1 else 0

private theorem coprimeCount_eq_prefix (x : ℝ) :
    upperSwitchSelbergCoprimeCount x = (residuesBelow (⌊x⌋₊ + 1) : ℝ) := by
  have source : Finset.Icc 0 ⌊x⌋₊ = range (⌊x⌋₊ + 1) := by
    ext n
    simp
  rw [upperSwitchSelbergCoprimeCount, source, residuesBelow]
  push_cast
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime 210 <;> simp [residualIndicator, h]

private theorem residualIndicator_periodic (n : ℕ) : residualIndicator (210 + n) = residualIndicator n := by
  simp only [residualIndicator, Nat.Coprime, Nat.gcd_self_add_left]

private theorem period_count : residuesBelow 210 = 48 := by decide +kernel

private theorem residuesBelow_add_period (n : ℕ) : residuesBelow (210 + n) = 48 + residuesBelow n := by
  calc
    _ = residuesBelow 210 + residuesBelow n := by
      simp only [residuesBelow, sum_range_add, residualIndicator_periodic]
    _ = _ := by rw [period_count]

private theorem residuesBelow_add_periods (full tail : ℕ) :
    residuesBelow (210 * full + tail) = 48 * full + residuesBelow tail := by
  induction full with
  | zero => simp
  | succ full previous =>
    rw [show 210 * (full + 1) + tail = 210 + (210 * full + tail) by omega,
      residuesBelow_add_period, previous]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem residue_count_check :
    (List.range 210).all (fun r => decide
      ((8 : ℤ) * ((r : ℤ) + 1) - 53 ≤ 35 * (residuesBelow (r + 1) : ℤ) ∧
        35 * (residuesBelow (r + 1) : ℤ) ≤ (8 : ℤ) * (r : ℤ) + 53)) = true := by
  decide +kernel

theorem upperSwitchSelbergCoprimeCount_error {x : ℝ} (nonnegative : 0 ≤ x) :
    |upperSwitchSelbergCoprimeCount x - (8 / 35) * x| ≤ 53 / 35 := by
  let full := ⌊x⌋₊ / 210
  let tail := ⌊x⌋₊ % 210
  have tailLt : tail < 210 := Nat.mod_lt _ (by decide)
  have decomposition : 210 * full + tail = ⌊x⌋₊ := by
    simpa only [full, tail, Nat.mul_comm] using Nat.div_add_mod ⌊x⌋₊ 210
  have castDecomposition : (210 : ℝ) * (full : ℝ) + (tail : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast decomposition
  have bounds := of_decide_eq_true (List.all_eq_true.mp residue_count_check tail (List.mem_range.mpr tailLt))
  have lower : (8 : ℝ) * ((tail : ℝ) + 1) - 53 ≤ 35 * (residuesBelow (tail + 1) : ℝ) := by
    exact_mod_cast bounds.1
  have upper : (35 : ℝ) * (residuesBelow (tail + 1) : ℝ) ≤ 8 * (tail : ℝ) + 53 := by
    exact_mod_cast bounds.2
  have countDecomposition : residuesBelow (⌊x⌋₊ + 1) = 48 * full + residuesBelow (tail + 1) := by
    rw [← decomposition, add_assoc, residuesBelow_add_periods]
  rw [coprimeCount_eq_prefix, countDecomposition]
  push_cast
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le nonnegative]⟩

def upperSwitchSelbergHarmonicOffset : ℝ :=
  eulerMascheroniConstant + log 2 + log 3 / 2 + log 5 / 4 + log 7 / 6

private theorem certifiedLog_bounds (x lower upper : ℚ)
    (valid : (LowerRowProof.Bound.logarithm x).valid = true)
    (lo : lower ≤ (LowerRowProof.Bound.logarithm x).lo)
    (hi : (LowerRowProof.Bound.logarithm x).hi ≤ upper) :
    (lower : ℝ) ≤ log (x : ℝ) ∧ log (x : ℝ) ≤ (upper : ℝ) := by
  have bound := (LowerRowProof.Bound.logarithm x).sound valid
  exact ⟨(Rat.cast_le.mpr lo).trans bound.1, bound.2.trans (Rat.cast_le.mpr hi)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem upperSwitchSelbergHarmonicOffset_bounds :
    2.54634 ≤ upperSwitchSelbergHarmonicOffset ∧ upperSwitchSelbergHarmonicOffset ≤ 2.547 := by
  have two := certifiedLog_bounds 2 0.6931471 0.6931473 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have three := certifiedLog_bounds 3 1.0986122 1.0986124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have five := certifiedLog_bounds 5 1.6094378 1.6094380 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have seven := certifiedLog_bounds 7 1.9459100 1.9459103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at two three five seven
  unfold upperSwitchSelbergHarmonicOffset
  constructor <;> linarith [two.1, two.2, three.1, three.2, five.1, five.2, seven.1, seven.2,
    EulerGamma.gamma_bounds.1, EulerGamma.gamma_bounds.2]

private theorem coprimeCount_mono : Monotone upperSwitchSelbergCoprimeCount := by
  intro x y ordered
  unfold upperSwitchSelbergCoprimeCount
  apply sum_le_sum_of_subset_of_nonneg
  · intro n inLeft
    exact mem_Icc.mpr ⟨(mem_Icc.mp inLeft).1, (mem_Icc.mp inLeft).2.trans (Nat.floor_mono ordered)⟩
  · intro n _ _
    split_ifs <;> norm_num

private theorem coprimeHarmonic_difference {x y : ℝ} (ordered : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, upperSwitchSelbergHarmonicCoefficient n) =
      upperSwitchSelbergCoprimeHarmonic y - upperSwitchSelbergCoprimeHarmonic x := by
  have floorOrder := Nat.floor_mono ordered
  have separate : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    rw [Finset.disjoint_left]
    intro n first second
    exact (not_lt_of_ge (mem_Icc.mp first).2) (mem_Ioc.mp second).1
  have partition : Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ = Finset.Icc 1 ⌊y⌋₊ := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  simp only [upperSwitchSelbergCoprimeHarmonic]
  rw [← partition, sum_union separate]
  ring

private def inverseSquare (x : ℝ) : ℝ := (x ^ 2)⁻¹

private theorem inverseSquare_continuousOn {x y : ℝ} (positive : 0 < x) :
    ContinuousOn inverseSquare (Set.Icc x y) := by
  intro t ht
  have tPositive := positive.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  unfold inverseSquare
  fun_prop (disch := positivity)

private theorem harmonicWeight_hasDerivAt {t : ℝ} (positive : 0 < t) :
    HasDerivAt (fun v : ℝ => v⁻¹) (-inverseSquare t) t := by
  simpa [inverseSquare, div_eq_mul_inv] using (hasDerivAt_id' t).fun_inv positive.ne'

private theorem coprimeHarmonic_abel {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    upperSwitchSelbergCoprimeHarmonic y - upperSwitchSelbergCoprimeHarmonic x =
      y⁻¹ * upperSwitchSelbergCoprimeCount y - x⁻¹ * upperSwitchSelbergCoprimeCount x +
        ∫ t in x..y, inverseSquare t * upperSwitchSelbergCoprimeCount t := by
  let coefficient (n : ℕ) : ℝ := if n.Coprime 210 then 1 else 0
  have derivative (t : ℝ) (ht : t ∈ Set.Icc x y) := harmonicWeight_hasDerivAt (positive.trans_le ht.1)
  have integrable : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc x y) := by
    apply ContinuousOn.integrableOn_Icc
    apply (inverseSquare_continuousOn (y := y) positive).neg.congr
    intro t ht
    exact (derivative t ht).deriv
  have summation := sum_mul_eq_sub_sub_integral_mul coefficient (f := fun t : ℝ => t⁻¹)
    positive.le ordered (fun t ht => (derivative t ht).differentiableAt) integrable
  change (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹ * coefficient n) =
    y⁻¹ * upperSwitchSelbergCoprimeCount y - x⁻¹ * upperSwitchSelbergCoprimeCount x -
      ∫ t in Set.Ioc x y, deriv (fun v : ℝ => v⁻¹) t * upperSwitchSelbergCoprimeCount t at summation
  have sumWeight : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹ * coefficient n) =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, upperSwitchSelbergHarmonicCoefficient n := by
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime 210 <;> simp [coefficient, h]
  rw [sumWeight, coprimeHarmonic_difference ordered] at summation
  rw [summation, intervalIntegral.integral_of_le ordered, ← sub_neg_eq_add, ← integral_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change deriv (fun v : ℝ => v⁻¹) t * upperSwitchSelbergCoprimeCount t =
    -(inverseSquare t * upperSwitchSelbergCoprimeCount t)
  rw [(derivative t ⟨ht.1.le, ht.2⟩).deriv, neg_mul]

private theorem inverseSquare_integral {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    (∫ t in x..y, inverseSquare t) = x⁻¹ - y⁻¹ := by
  have derivative (t : ℝ) (member : t ∈ Set.Icc x y) :
      HasDerivAt (fun v : ℝ => -(v⁻¹)) (inverseSquare t) t := by
    simpa only [neg_neg] using (harmonicWeight_hasDerivAt (positive.trans_le member.1)).fun_neg
  calc
    _ = -(y⁻¹) - (-(x⁻¹)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun v : ℝ => -(v⁻¹)) ordered
      · intro t ht
        exact (derivative t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact derivative t ⟨ht.1.le, ht.2.le⟩
      · exact (inverseSquare_continuousOn positive).intervalIntegrable_of_Icc ordered
    _ = _ := by ring

private theorem log_baseline_integral {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    (∫ t in x..y, inverseSquare t * ((8 / 35 : ℝ) * t)) =
      (8 / 35) * Real.log y - (8 / 35) * Real.log x := by
  have derivative (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt (fun v => (8 / 35 : ℝ) * Real.log v) (inverseSquare t * ((8 / 35 : ℝ) * t)) t := by
    have tPositive := positive.trans_le ht.1
    have value : (8 / 35 : ℝ) * t⁻¹ = inverseSquare t * ((8 / 35 : ℝ) * t) := by
      unfold inverseSquare
      field_simp [tPositive.ne']
    rw [← value]
    exact (Real.hasDerivAt_log tPositive.ne').const_mul (8 / 35)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
  · intro t ht
    exact (derivative t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact derivative t ⟨ht.1.le, ht.2.le⟩
  · exact ((inverseSquare_continuousOn positive).mul
      (continuous_id.const_mul (8 / 35 : ℝ)).continuousOn).intervalIntegrable_of_Icc ordered

private def coprimeCountDefect (x : ℝ) : ℝ :=
  upperSwitchSelbergCoprimeCount x - (8 / 35) * x

private def coprimeHarmonicDefect (x : ℝ) : ℝ :=
  upperSwitchSelbergCoprimeHarmonic x - (8 / 35) * Real.log x

private theorem coprimeCountDefect_integrable {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    IntervalIntegrable (fun t => inverseSquare t * coprimeCountDefect t) volume x y := by
  have square : ContinuousOn inverseSquare (Set.uIcc x y) :=
    Set.uIcc_of_le ordered ▸ inverseSquare_continuousOn positive
  have count := coprimeCount_mono.intervalIntegrable (μ := volume) (a := x) (b := y)
  have linear := (continuous_id.const_mul (8 / 35 : ℝ)).intervalIntegrable (μ := volume) x y
  exact (count.sub linear).continuousOn_mul square

private theorem coprimeHarmonicDefect_abel {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    coprimeHarmonicDefect y - coprimeHarmonicDefect x =
      y⁻¹ * coprimeCountDefect y - x⁻¹ * coprimeCountDefect x +
        ∫ t in x..y, inverseSquare t * coprimeCountDefect t := by
  have square : ContinuousOn inverseSquare (Set.uIcc x y) :=
    Set.uIcc_of_le ordered ▸ inverseSquare_continuousOn positive
  have count := (coprimeCount_mono.intervalIntegrable (μ := volume) (a := x) (b := y)).continuousOn_mul square
  have linear : IntervalIntegrable (fun t => inverseSquare t * ((8 / 35 : ℝ) * t)) volume x y :=
    ((continuous_id.const_mul (8 / 35 : ℝ)).intervalIntegrable (μ := volume) x y).continuousOn_mul square
  have splitIntegral : (∫ t in x..y, inverseSquare t * coprimeCountDefect t) =
      (∫ t in x..y, inverseSquare t * upperSwitchSelbergCoprimeCount t) -
        ∫ t in x..y, inverseSquare t * ((8 / 35 : ℝ) * t) := by
    rw [← intervalIntegral.integral_sub count linear]
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_sub _ _ _
  have rightPositive := positive.trans_le ordered
  have cancelRight : y⁻¹ * ((8 / 35 : ℝ) * y) = 8 / 35 := by field_simp [rightPositive.ne']
  have cancelLeft : x⁻¹ * ((8 / 35 : ℝ) * x) = 8 / 35 := by field_simp [positive.ne']
  have summation := coprimeHarmonic_abel positive ordered
  rw [coprimeHarmonicDefect, coprimeHarmonicDefect, splitIntegral, log_baseline_integral positive ordered]
  simp only [coprimeCountDefect, mul_sub, cancelRight, cancelLeft]
  linarith

private theorem coprimeHarmonicDefect_oscillation {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    |coprimeHarmonicDefect y - coprimeHarmonicDefect x| ≤ 106 / (35 * x) := by
  have countBound {t : ℝ} (nonnegative : 0 ≤ t) :
      -(53 / 35 : ℝ) ≤ coprimeCountDefect t ∧ coprimeCountDefect t ≤ 53 / 35 :=
    abs_le.mp (upperSwitchSelbergCoprimeCount_error nonnegative)
  have square : IntervalIntegrable inverseSquare volume x y :=
    (inverseSquare_continuousOn positive).intervalIntegrable_of_Icc ordered
  have countIntegrable := coprimeCountDefect_integrable positive ordered
  have lower := intervalIntegral.integral_mono_on ordered
    (square.mul_const (-(53 / 35 : ℝ))) countIntegrable (fun t ht =>
      mul_le_mul_of_nonneg_left (countBound (positive.le.trans ht.1)).1 (by unfold inverseSquare; positivity))
  have upper := intervalIntegral.integral_mono_on ordered countIntegrable
    (square.mul_const (53 / 35 : ℝ)) (fun t ht =>
      mul_le_mul_of_nonneg_left (countBound (positive.le.trans ht.1)).2 (by unfold inverseSquare; positivity))
  rw [intervalIntegral.integral_mul_const, inverseSquare_integral positive ordered] at lower upper
  have left := countBound positive.le
  have right := countBound (positive.le.trans ordered)
  have leftInv : 0 ≤ x⁻¹ := inv_nonneg.mpr positive.le
  have rightInv : 0 ≤ y⁻¹ := inv_nonneg.mpr (positive.le.trans ordered)
  have fee : (106 : ℝ) / (35 * x) = 2 * (53 / 35) * x⁻¹ := by
    field_simp [positive.ne']
    ring
  rw [coprimeHarmonicDefect_abel positive ordered, fee]
  apply abs_le.mpr
  constructor <;> linarith [mul_le_mul_of_nonneg_left left.1 leftInv,
    mul_le_mul_of_nonneg_left left.2 leftInv, mul_le_mul_of_nonneg_left right.1 rightInv,
    mul_le_mul_of_nonneg_left right.2 rightInv]

private theorem coprime_indicator_eq_moebius (n : ℕ) :
    (if n.Coprime 210 then 1 else 0 : ℝ) =
      ∑ d ∈ (210 : ℕ).divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  let common := n.gcd 210
  have commonPositive : 0 < common := Nat.gcd_pos_of_pos_right n (by decide)
  have divisors : ((210 : ℕ).divisors.filter (fun d => d ∣ n)) = common.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, common, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, commonPositive.ne'⟩,
      fun h => ⟨⟨h.1.2, by decide⟩, h.1.1⟩⟩
  rw [← sum_filter, divisors]
  have identity := congrArg (fun f : ArithmeticFunction ℝ => f common)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  change ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (ArithmeticFunction.moebius : ArithmeticFunction ℝ))
    common = (1 : ArithmeticFunction ℝ) common at identity
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) a *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) b)] at identity
  calc
    _ = (1 : ArithmeticFunction ℝ) common := by simp [ArithmeticFunction.one_apply, Nat.Coprime, common]
    _ = _ := by
      rw [← identity]
      apply sum_congr rfl
      intro d member
      have divides := (Nat.mem_divisors.mp member).1
      have positive : 0 < d := Nat.pos_of_dvd_of_pos divides commonPositive
      have quotientPositive := Nat.div_pos (Nat.le_of_dvd commonPositive divides) positive
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.intCoe_apply,
        ArithmeticFunction.zeta_apply_ne quotientPositive.ne', Nat.cast_one, one_mul]

private theorem harmonic_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have indices : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    rw [harmonic_succ, indices, sum_insert (by simp [mem_Icc]), ← ih]
    push_cast
    ring

private theorem sum_multiples_inverse (x : ℝ) {d : ℕ} (positive : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n), (n : ℝ)⁻¹) =
      (d : ℝ)⁻¹ * (harmonic ⌊x / (d : ℝ)⌋₊ : ℝ) := by
  have castPos : (0 : ℝ) < d := by exact_mod_cast positive
  have support : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n) =
      (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).image (fun n => d * n) := by
    ext n
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨member, k, rfl⟩
      have bounds := mem_Icc.mp member
      have kPos : 0 < k := by
        cases k with
        | zero => simp at bounds
        | succ k => exact Nat.succ_pos _
      have product := (Nat.le_floor_iff' (Nat.mul_pos positive kPos).ne').mp bounds.2
      push_cast at product
      exact ⟨k, mem_Icc.mpr ⟨kPos, Nat.le_floor ((le_div_iff₀ castPos).mpr (by rwa [mul_comm]))⟩, rfl⟩
    · rintro ⟨k, member, rfl⟩
      have bounds := mem_Icc.mp member
      have quotient := (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.mp bounds.1)).mp bounds.2
      have product : ((d * k : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul, mul_comm]
        exact (le_div_iff₀ castPos).mp quotient
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos positive bounds.1, Nat.le_floor product⟩, dvd_mul_right _ _⟩
  rw [support, sum_image (fun _ _ _ _ equal => Nat.eq_of_mul_eq_mul_left positive equal), harmonic_eq_sum_Icc,
    mul_sum]
  apply sum_congr rfl
  intro n _
  rw [Nat.cast_mul, mul_inv_rev, mul_comm]

private def divisorWeight (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

private theorem coprimeHarmonic_inclusion_exclusion (x : ℝ) :
    upperSwitchSelbergCoprimeHarmonic x =
      ∑ d ∈ (210 : ℕ).divisors, divisorWeight d * (harmonic ⌊x / (d : ℝ)⌋₊ : ℝ) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if n.Coprime 210 then 1 else 0 : ℝ) * (n : ℝ)⁻¹ := by
      unfold upperSwitchSelbergCoprimeHarmonic
      apply sum_congr rfl
      intro n _
      by_cases coprime : n.Coprime 210 <;> simp [coprime]
    _ = ∑ d ∈ (210 : ℕ).divisors, (ArithmeticFunction.moebius d : ℝ) *
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ∣ n), (n : ℝ)⁻¹) := by
      simp_rw [coprime_indicator_eq_moebius, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro n _
      split_ifs <;> simp_all
    _ = _ := by
      apply sum_congr rfl
      intro d member
      have positive := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp member).1 (by decide : 0 < (210 : ℕ))
      simp only [sum_multiples_inverse x positive, divisorWeight, div_eq_mul_inv, mul_assoc]

set_option maxRecDepth 20000 in
private theorem headDivisors :
    (210 : ℕ).divisors = {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem headMoebius :
    ArithmeticFunction.moebius 1 = 1 ∧ ArithmeticFunction.moebius 2 = -1 ∧
      ArithmeticFunction.moebius 3 = -1 ∧ ArithmeticFunction.moebius 5 = -1 ∧
      ArithmeticFunction.moebius 6 = 1 ∧ ArithmeticFunction.moebius 7 = -1 ∧
      ArithmeticFunction.moebius 10 = 1 ∧ ArithmeticFunction.moebius 14 = 1 ∧
      ArithmeticFunction.moebius 15 = 1 ∧ ArithmeticFunction.moebius 21 = 1 ∧
      ArithmeticFunction.moebius 30 = -1 ∧ ArithmeticFunction.moebius 35 = 1 ∧
      ArithmeticFunction.moebius 42 = -1 ∧ ArithmeticFunction.moebius 70 = -1 ∧
      ArithmeticFunction.moebius 105 = -1 ∧ ArithmeticFunction.moebius 210 = 1 := by
  decide +kernel

private theorem divisorWeight_mass : (∑ d ∈ (210 : ℕ).divisors, divisorWeight d) = 8 / 35 := by
  obtain ⟨one, two, three, five, six, seven, ten, fourteen, fifteen, twentyone, thirty, thirtyfive,
    fortytwo, seventy, hundredfive, twohundredten⟩ := headMoebius
  norm_num [headDivisors, sum_insert, divisorWeight, one, two, three, five, six, seven, ten, fourteen,
    fifteen, twentyone, thirty, thirtyfive, fortytwo, seventy, hundredfive, twohundredten]

private theorem divisorWeight_log_mass :
    (∑ d ∈ (210 : ℕ).divisors, divisorWeight d * Real.log (d : ℝ)) =
      -(8 / 35) * (Real.log 2 + Real.log 3 / 2 + Real.log 5 / 4 + Real.log 7 / 6) := by
  have logProduct (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Real.log (a * b) = Real.log a + Real.log b :=
    Real.log_mul ha hb
  have logSix : Real.log 6 = Real.log 2 + Real.log 3 := by
    simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using logProduct 2 3 (by norm_num) (by norm_num)
  have logTen : Real.log 10 = Real.log 2 + Real.log 5 := by
    simpa only [show (2 : ℝ) * 5 = 10 by norm_num] using logProduct 2 5 (by norm_num) (by norm_num)
  have logFourteen : Real.log 14 = Real.log 2 + Real.log 7 := by
    simpa only [show (2 : ℝ) * 7 = 14 by norm_num] using logProduct 2 7 (by norm_num) (by norm_num)
  have logFifteen : Real.log 15 = Real.log 3 + Real.log 5 := by
    simpa only [show (3 : ℝ) * 5 = 15 by norm_num] using logProduct 3 5 (by norm_num) (by norm_num)
  have logTwentyone : Real.log 21 = Real.log 3 + Real.log 7 := by
    simpa only [show (3 : ℝ) * 7 = 21 by norm_num] using logProduct 3 7 (by norm_num) (by norm_num)
  have logThirty : Real.log 30 = Real.log 2 + Real.log 15 := by
    simpa only [show (2 : ℝ) * 15 = 30 by norm_num] using logProduct 2 15 (by norm_num) (by norm_num)
  have logThirtyfive : Real.log 35 = Real.log 5 + Real.log 7 := by
    simpa only [show (5 : ℝ) * 7 = 35 by norm_num] using logProduct 5 7 (by norm_num) (by norm_num)
  have logFortytwo : Real.log 42 = Real.log 6 + Real.log 7 := by
    simpa only [show (6 : ℝ) * 7 = 42 by norm_num] using logProduct 6 7 (by norm_num) (by norm_num)
  have logSeventy : Real.log 70 = Real.log 2 + Real.log 35 := by
    simpa only [show (2 : ℝ) * 35 = 70 by norm_num] using logProduct 2 35 (by norm_num) (by norm_num)
  have logHundredfive : Real.log 105 = Real.log 3 + Real.log 35 := by
    simpa only [show (3 : ℝ) * 35 = 105 by norm_num] using logProduct 3 35 (by norm_num) (by norm_num)
  have logTwohundredten : Real.log 210 = Real.log 6 + Real.log 35 := by
    simpa only [show (6 : ℝ) * 35 = 210 by norm_num] using logProduct 6 35 (by norm_num) (by norm_num)
  obtain ⟨one, two, three, five, six, seven, ten, fourteen, fifteen, twentyone, thirty, thirtyfive,
    fortytwo, seventy, hundredfive, twohundredten⟩ := headMoebius
  norm_num [headDivisors, sum_insert, divisorWeight, one, two, three, five, six, seven, ten, fourteen,
    fifteen, twentyone, thirty, thirtyfive, fortytwo, seventy, hundredfive, twohundredten,
    logSix, logTen, logFourteen, logFifteen, logTwentyone, logThirty, logThirtyfive, logFortytwo,
    logSeventy, logHundredfive, logTwohundredten]
  ring

private theorem positive_multiple_tendsto {d : ℕ} (positive : 0 < d) :
    Tendsto (fun n : ℕ => d * (n + 1)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro bound
  apply eventually_atTop.mpr
  refine ⟨bound, fun n ordered => ?_⟩
  calc
    bound ≤ n + 1 := by omega
    _ = 1 * (n + 1) := by simp
    _ ≤ d * (n + 1) := Nat.mul_le_mul_right _ positive

private def harmonicPeriodEndpoint (n : ℕ) : ℝ := ((210 * (n + 1) : ℕ) : ℝ)

private theorem harmonicPeriodEndpoint_tendsto : Tendsto harmonicPeriodEndpoint atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (positive_multiple_tendsto (d := 210) (by decide))

private theorem divisorHarmonic_tendsto {d : ℕ} (member : d ∈ (210 : ℕ).divisors) :
    Tendsto (fun n : ℕ => (harmonic ⌊harmonicPeriodEndpoint n / (d : ℝ)⌋₊ : ℝ) -
      Real.log (harmonicPeriodEndpoint n)) atTop (𝓝 (eulerMascheroniConstant - Real.log d)) := by
  have divides := (Nat.mem_divisors.mp member).1
  have dPositive := Nat.pos_of_dvd_of_pos divides (by decide : 0 < (210 : ℕ))
  have dCastPositive : (0 : ℝ) < d := by exact_mod_cast dPositive
  have quotientPositive : 0 < 210 / d :=
    Nat.div_pos (Nat.le_of_dvd (by decide) divides) dPositive
  have constant : Tendsto (fun _ : ℕ => Real.log (d : ℝ)) atTop (𝓝 (Real.log (d : ℝ))) := tendsto_const_nhds
  have limit := (Real.tendsto_harmonic_sub_log.comp (positive_multiple_tendsto quotientPositive)).sub constant
  apply limit.congr
  intro n
  have endpointPos : 0 < harmonicPeriodEndpoint n := by
    unfold harmonicPeriodEndpoint
    positivity
  have quotient : harmonicPeriodEndpoint n / (d : ℝ) = (((210 / d) * (n + 1) : ℕ) : ℝ) := by
    apply (div_eq_iff dCastPositive.ne').mpr
    unfold harmonicPeriodEndpoint
    exact_mod_cast (calc
      210 * (n + 1) = (210 / d * d) * (n + 1) := by rw [Nat.div_mul_cancel divides]
      _ = 210 / d * (n + 1) * d := by ac_rfl)
  have logSplit : Real.log (harmonicPeriodEndpoint n) = Real.log (harmonicPeriodEndpoint n / (d : ℝ)) +
      Real.log (d : ℝ) := by
    rw [Real.log_div endpointPos.ne' dCastPositive.ne']
    ring
  simp only [Function.comp_apply]
  rw [logSplit, quotient, Nat.floor_natCast]
  ring

private theorem coprimeHarmonicDefect_tendsto :
    Tendsto (fun n : ℕ => coprimeHarmonicDefect (harmonicPeriodEndpoint n)) atTop
      (𝓝 ((8 / 35) * upperSwitchSelbergHarmonicOffset)) := by
  have summed := tendsto_finsetSum (210 : ℕ).divisors (fun d member =>
    (divisorHarmonic_tendsto member).const_mul (divisorWeight d))
  have leftEquality (n : ℕ) :
      (∑ d ∈ (210 : ℕ).divisors, divisorWeight d *
        ((harmonic ⌊harmonicPeriodEndpoint n / (d : ℝ)⌋₊ : ℝ) - Real.log (harmonicPeriodEndpoint n))) =
        coprimeHarmonicDefect (harmonicPeriodEndpoint n) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← coprimeHarmonic_inclusion_exclusion, ← sum_mul, divisorWeight_mass, coprimeHarmonicDefect]
  have rightEquality :
      (∑ d ∈ (210 : ℕ).divisors, divisorWeight d * (eulerMascheroniConstant - Real.log (d : ℝ))) =
        (8 / 35) * upperSwitchSelbergHarmonicOffset := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, divisorWeight_mass, divisorWeight_log_mass, upperSwitchSelbergHarmonicOffset]
    ring
  rw [← rightEquality]
  exact summed.congr leftEquality

/-- Partial summation propagates the modulo-210 counting error to the closed harmonic cutoff. -/
theorem upperSwitchSelbergCoprimeHarmonic_error_sharp {x : ℝ} (positive : 0 < x) :
    |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) *
      (Real.log x + upperSwitchSelbergHarmonicOffset)| ≤ 106 / (35 * x) := by
  have eventualBound : ∀ᶠ n in (atTop : Filter ℕ),
      |coprimeHarmonicDefect (harmonicPeriodEndpoint n) - coprimeHarmonicDefect x| ≤ 106 / (35 * x) :=
    ((tendsto_atTop.mp harmonicPeriodEndpoint_tendsto) x).mono fun _ ordered =>
      coprimeHarmonicDefect_oscillation positive ordered
  have difference := coprimeHarmonicDefect_tendsto.sub (tendsto_const_nhds (x := coprimeHarmonicDefect x))
  have limit := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp difference) eventualBound
  have identity : upperSwitchSelbergCoprimeHarmonic x - (8 / 35) *
      (Real.log x + upperSwitchSelbergHarmonicOffset) =
      -((8 / 35) * upperSwitchSelbergHarmonicOffset - coprimeHarmonicDefect x) := by
    unfold coprimeHarmonicDefect
    ring
  rwa [identity, abs_neg]

private theorem coprimeHarmonic_eq_one {x : ℝ} (oneLe : 1 ≤ x) (tenLt : x < 10) :
    upperSwitchSelbergCoprimeHarmonic x = 1 := by
  have floorLt : ⌊x⌋₊ < 10 := (Nat.floor_lt (by linarith : 0 ≤ x)).mpr (by exact_mod_cast tenLt)
  have check : ∀ n ∈ Finset.Icc 2 9, ¬ n.Coprime 210 := by decide +kernel
  unfold upperSwitchSelbergCoprimeHarmonic
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff x).mpr oneLe⟩)]
  · norm_num
  · intro n member different
    have bounds := mem_Icc.mp member
    simp only [upperSwitchSelbergHarmonicCoefficient_apply,
      ite_eq_right (check n (mem_Icc.mpr ⟨by omega, by omega⟩))]

private theorem coprimeHarmonic_weighted_error_below_one {x : ℝ} (positive : 0 < x) (oneLt : x < 1) :
    |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) *
      (Real.log x + upperSwitchSelbergHarmonicOffset)| * x ^ (2 / 5 : ℝ) ≤ 0.8 := by
  have harmonicZero : upperSwitchSelbergCoprimeHarmonic x = 0 := by
    simp [upperSwitchSelbergCoprimeHarmonic, Nat.floor_eq_zero.mpr oneLt]
  have offset := upperSwitchSelbergHarmonicOffset_bounds
  have powerLe : x ^ (2 / 5 : ℝ) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow positive.le oneLt.le (by norm_num)
      _ = _ := Real.one_rpow _
  rw [harmonicZero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (8 / 35 : ℝ))]
  by_cases sign : 0 ≤ Real.log x + upperSwitchSelbergHarmonicOffset
  · rw [abs_of_nonneg sign]
    have logNonpositive := Real.log_nonpos positive.le oneLt.le
    calc
      _ ≤ (8 / 35 : ℝ) * 2.547 * 1 := by
        apply mul_le_mul _ powerLe (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left (by linarith [offset.2]) (by norm_num)
      _ ≤ _ := by norm_num
  · rw [abs_of_nonpos (le_of_not_ge sign)]
    have exponent : -(Real.log x * (2 / 5 : ℝ)) ≤ Real.exp (-(Real.log x * (2 / 5 : ℝ))) :=
      (by linarith : -(Real.log x * (2 / 5 : ℝ)) ≤ -(Real.log x * (2 / 5 : ℝ)) + 1)
        |>.trans (Real.add_one_le_exp _)
    have scaled := mul_le_mul_of_nonneg_right exponent (Real.exp_nonneg (Real.log x * (2 / 5 : ℝ)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.rpow_def_of_pos positive] at scaled
    have weightedLog : (-Real.log x) * x ^ (2 / 5 : ℝ) ≤ 5 / 2 := by
      nlinarith only [scaled]
    calc
      _ ≤ (8 / 35 : ℝ) * (-Real.log x) * x ^ (2 / 5 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [offset.1]) (by norm_num)) (by positivity)
      _ = (8 / 35 : ℝ) * ((-Real.log x) * x ^ (2 / 5 : ℝ)) := by ring
      _ ≤ (8 / 35 : ℝ) * (5 / 2) := mul_le_mul_of_nonneg_left weightedLog (by norm_num)
      _ ≤ _ := by norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem coprimeHarmonic_weighted_error_below_ten {x : ℝ} (oneLe : 1 ≤ x) (tenLt : x < 10) :
    |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) *
      (Real.log x + upperSwitchSelbergHarmonicOffset)| * x ^ (2 / 5 : ℝ) ≤ 0.8 := by
  have offset := upperSwitchSelbergHarmonicOffset_bounds
  have positive : 0 < x := zero_lt_one.trans_le oneLe
  have logThree := certifiedLog_bounds 3 1.09 1.10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have logTen := certifiedLog_bounds 10 2.30 2.40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at logThree logTen
  have powerLe : x ^ (2 / 5 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le oneLe (by norm_num)
  rw [coprimeHarmonic_eq_one oneLe tenLt]
  by_cases first : x ≤ 3
  · have logLow := Real.log_nonneg oneLe
    have logHigh := (Real.log_le_log positive first).trans logThree.2
    have bound : |1 - (8 / 35 : ℝ) * (Real.log x + upperSwitchSelbergHarmonicOffset)| ≤ 0.42 :=
      abs_le.mpr ⟨by linarith [offset.2], by linarith [offset.1]⟩
    have rootBound : Real.sqrt x ≤ 1.8 := (Real.sqrt_le_left (by norm_num)).mpr (first.trans (by norm_num))
    exact (mul_le_mul bound (powerLe.trans rootBound) (by positivity) (by norm_num)).trans (by norm_num)
  · have logLow := logThree.1.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (le_of_not_ge first))
    have logHigh := (Real.log_le_log positive tenLt.le).trans logTen.2
    have bound : |1 - (8 / 35 : ℝ) * (Real.log x + upperSwitchSelbergHarmonicOffset)| ≤ 0.17 :=
      abs_le.mpr ⟨by linarith [offset.2], by linarith [offset.1]⟩
    have rootBound : Real.sqrt x ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (tenLt.le.trans (by norm_num))
    exact (mul_le_mul bound (powerLe.trans rootBound) (by positivity) (by norm_num)).trans (by norm_num)

private theorem coprimeHarmonic_weighted_error_of_ten_le {x : ℝ} (tenLe : 10 ≤ x) :
    |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) *
      (Real.log x + upperSwitchSelbergHarmonicOffset)| * x ^ (2 / 5 : ℝ) ≤ 0.8 := by
  have positive : 0 < x := by linarith
  have tenPower : (19 / 5 : ℝ) ≤ (10 : ℝ) ^ (3 / 5 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 5)
      (by positivity : 0 ≤ (10 : ℝ) ^ (3 / 5 : ℝ)) (by decide : (5 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num [Real.rpow_ofNat]
  have powerLower := tenPower.trans (Real.rpow_le_rpow (by norm_num) tenLe (by norm_num : (0 : ℝ) ≤ 3 / 5))
  have powerPos := Real.rpow_pos_of_pos positive (2 / 5)
  calc
    _ ≤ 106 / (35 * x) * x ^ (2 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right (upperSwitchSelbergCoprimeHarmonic_error_sharp positive) powerPos.le
    _ = (106 / 35) / x ^ (3 / 5 : ℝ) := by
      rw [show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num, Real.rpow_sub positive, Real.rpow_one]
      field_simp [positive.ne', powerPos.ne']
    _ ≤ _ := (div_le_iff₀ (Real.rpow_pos_of_pos positive _)).mpr (by linarith)

/-- The harmonic error bound used inside the Selberg convolution. -/
theorem upperSwitchSelbergCoprimeHarmonic_error {x : ℝ} (positive : 0 < x) :
    |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) *
      (Real.log x + upperSwitchSelbergHarmonicOffset)| ≤ 0.8 * x ^ (-(2 / 5) : ℝ) := by
  rw [Real.rpow_neg positive.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos positive _)).mpr
  by_cases oneLt : x < 1
  · exact coprimeHarmonic_weighted_error_below_one positive oneLt
  · by_cases tenLt : x < 10
    · exact coprimeHarmonic_weighted_error_below_ten (le_of_not_gt oneLt) tenLt
    · exact coprimeHarmonic_weighted_error_of_ten_le (le_of_not_gt tenLt)

#print axioms upperSwitchSelbergCoprimeCount_error
#print axioms upperSwitchSelbergHarmonicOffset_bounds
#print axioms upperSwitchSelbergCoprimeHarmonic_error_sharp
#print axioms upperSwitchSelbergCoprimeHarmonic_error

end

end ChenSections.MiddleRevised
