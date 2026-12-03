import ChenSections.IntegratedZetaPerronFormula
import Schoenfeld.Psi1

namespace ChenSections.PilotZetaSmoothing

open Complex Real ArithmeticFunction Chebyshev UpperSupportProof

noncomputable section

/-- The normalized zero mass read from the multiplicity-indexed canonical ξ zeros. -/
def xiWindowZeroMass (height : ℝ) : ℝ :=
  ∑' index : RiemannXiZerosIndex,
    min (1 / ‖riemannXiZeros index‖) (height / ‖riemannXiZeros index‖ ^ 2)

theorem xiWindowZeroMass_nonneg (height : ℝ) (heightNonnegative : 0 ≤ height) :
    0 ≤ xiWindowZeroMass height :=
  tsum_nonneg fun _ => le_min (by positivity) (by positivity)

theorem xiWindowZeroMass_summable [GeneralizedRiemannHypothesis]
    {height : ℝ} (heightNonnegative : 0 ≤ height) :
    Summable (fun index : RiemannXiZerosIndex =>
      min (1 / ‖riemannXiZeros index‖) (height / ‖riemannXiZeros index‖ ^ 2)) := by
  have total := (XiHadamardBridge.xi_zero_mass).summable.mul_left height
  refine Summable.of_nonneg_of_le (fun _ => le_min (by positivity) (by positivity)) ?_ total
  intro index
  change min (1 / ‖riemannXiZeros index‖) (height / ‖riemannXiZeros index‖ ^ 2) ≤
    height * (‖riemannXiZeros index‖ ^ 2)⁻¹
  rw [← div_eq_mul_inv height]
  exact min_le_right _ _

theorem xiWindowZeroMass_mono [GeneralizedRiemannHypothesis] {lower upper : ℝ}
    (lowerNonnegative : 0 ≤ lower) (ordered : lower ≤ upper) :
    xiWindowZeroMass lower ≤ xiWindowZeroMass upper := by
  exact (xiWindowZeroMass_summable lowerNonnegative).tsum_le_tsum
    (fun _ => min_le_min le_rfl (div_le_div_of_nonneg_right ordered (sq_nonneg _)))
    (xiWindowZeroMass_summable (lowerNonnegative.trans ordered))

private theorem integratedPsi_eq_psi1 (x : ℝ) : integratedPsi x = Schoenfeld.psi1 x := by
  have cutoffs : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := by
    apply Nat.ceil_le.mpr
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
  unfold integratedPsi Schoenfeld.psi1
  calc
    _ = ∑ index ∈ Finset.range (⌊x⌋₊ + 1), (x - (index : ℝ)) * vonMangoldt index := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr cutoffs) ?_
      intro index inside outside
      have xLower : x ≤ (index : ℝ) :=
        le_of_not_gt (fun smaller => outside (Finset.mem_range.mpr (Nat.lt_ceil.mpr smaller)))
      rcases eq_or_ne index 0 with rfl | indexNonzero
      · simp
      have xUpper : (index : ℝ) ≤ x :=
        (Nat.le_floor_iff' indexNonzero).mp (Nat.le_of_lt_succ (Finset.mem_range.mp inside))
      simp [le_antisymm xLower xUpper]
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def xiPerronTerm (x : ℝ) (index : RiemannXiZerosIndex) : ℂ :=
  (x : ℂ) ^ (riemannXiZeros index + 1) / (riemannXiZeros index * (riemannXiZeros index + 1))

private theorem xiPerronTerm_eq (x : ℝ) (index : RiemannXiZerosIndex) :
    xiPerronTerm x index =
      (x : ℂ) ^ (riemannXiZeros index + 1) / (riemannXiZeros index * (riemannXiZeros index + 1)) :=
  rfl

private theorem power_difference_norm {a b : ℝ} (aPositive : 0 < a) (ordered : a ≤ b)
    {zero : ℂ} (critical : zero.re = 1 / 2) :
    ‖(b : ℂ) ^ (zero + 1) - (a : ℂ) ^ (zero + 1)‖ ≤ ‖zero + 1‖ * ((b - a) * √b) := by
  have successorNonzero : zero + 1 ≠ 0 := by
    intro equality
    have := congrArg Complex.re equality
    norm_num [critical] at this
  have formula := integral_cpow (a := a) (b := b) (r := zero) (Or.inl (by rw [critical]; norm_num))
  have identity : (b : ℂ) ^ (zero + 1) - (a : ℂ) ^ (zero + 1) =
      (zero + 1) * ∫ x in a..b, (x : ℂ) ^ zero := by
    rw [formula]
    field_simp
  rw [identity, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have integralBound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x : ℝ => (x : ℂ) ^ zero) (C := √b) (fun x membership => by
      rw [Set.uIoc_of_le ordered] at membership
      have xPositive : 0 < x := aPositive.trans membership.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos xPositive, critical, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt membership.2)
  rw [abs_of_nonneg (sub_nonneg.mpr ordered)] at integralBound
  simpa only [mul_comm] using integralBound

private theorem norm_successor_power {x : ℝ} (positive : 0 < x)
    {zero : ℂ} (critical : zero.re = 1 / 2) :
    ‖(x : ℂ) ^ (zero + 1)‖ = x * √x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos positive, Complex.add_re, critical, Complex.one_re,
    show (1 / 2 + 1 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add positive,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem xiPerronTerm_difference [GeneralizedRiemannHypothesis]
    {a b : ℝ} (aPositive : 0 < a) (ordered : a < b) (index : RiemannXiZerosIndex) :
    ‖xiPerronTerm b index - xiPerronTerm a index‖ ≤
      (b - a) * √b * min (1 / ‖riemannXiZeros index‖)
        (2 * b / (b - a) / ‖riemannXiZeros index‖ ^ 2) := by
  have bPositive := aPositive.trans ordered
  have widthPositive : 0 < b - a := sub_pos.mpr ordered
  have critical := XiHadamardBridge.xi_zero_on_critical_line index
  have zeroNorm : 0 < ‖riemannXiZeros index‖ := norm_pos_iff.mpr (riemannXiZeros_ne_zero index)
  have normComparison := IntegratedZetaBounds.norm_le_norm_add_one_of_critical_line critical
  have successorNorm : 0 < ‖riemannXiZeros index + 1‖ := zeroNorm.trans_le normComparison
  have numeratorClose := power_difference_norm aPositive ordered.le critical
  have numeratorTriangle :
      ‖(b : ℂ) ^ (riemannXiZeros index + 1) - (a : ℂ) ^ (riemannXiZeros index + 1)‖ ≤
        2 * (b * √b) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_successor_power bPositive critical, norm_successor_power aPositive critical]
    have := mul_le_mul ordered.le (Real.sqrt_le_sqrt ordered.le) (Real.sqrt_nonneg _) bPositive.le
    linarith
  unfold xiPerronTerm
  rw [← sub_div, norm_div, norm_mul, mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · rw [div_le_iff₀ (mul_pos zeroNorm successorNorm)]
    refine numeratorClose.trans_eq ?_
    field_simp [zeroNorm.ne']
  · rw [div_le_iff₀ (mul_pos zeroNorm successorNorm)]
    calc
      _ ≤ 2 * (b * √b) := numeratorTriangle
      _ = (b - a) * √b * (2 * b / (b - a) / ‖riemannXiZeros index‖ ^ 2) *
          (‖riemannXiZeros index‖ * ‖riemannXiZeros index‖) := by
        field_simp [zeroNorm.ne', widthPositive.ne']
      _ ≤ _ := by gcongr

private theorem xiPerron_re_difference [GeneralizedRiemannHypothesis]
    {a b : ℝ} (aPositive : 0 < a) (ordered : a < b) :
    |(∑' i, xiPerronTerm b i).re - (∑' i, xiPerronTerm a i).re| ≤
      (b - a) * √b * xiWindowZeroMass (2 * b / (b - a)) := by
  have aSum : Summable (xiPerronTerm a) := (XiHadamardBridge.xi_integrated_zero_sum_bound aPositive).1
  have bSum : Summable (xiPerronTerm b) :=
    (XiHadamardBridge.xi_integrated_zero_sum_bound (aPositive.trans ordered)).1
  have heightNonnegative : 0 ≤ 2 * b / (b - a) :=
    div_nonneg (by linarith) (sub_nonneg.mpr ordered.le)
  rw [← Complex.sub_re, ← bSum.tsum_sub aSum]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold xiWindowZeroMass
  rw [← tsum_mul_left]
  exact tsum_of_norm_bounded ((xiWindowZeroMass_summable heightNonnegative).mul_left
    ((b - a) * √b)).hasSum (xiPerronTerm_difference aPositive ordered)

private theorem trivialSeries_abs_le {x : ℝ} (lower : 2 ≤ x) :
    |∑' index, trivialZeroTerm x index| ≤ 1 / 3 := by
  have xPositive : 0 < x := by linarith
  have inverseUpper : x⁻¹ ≤ (1 : ℝ) / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) lower
  have squaredUpper : x⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr xPositive.le) inverseUpper 2
  have scaled := mul_le_mul_of_nonneg_left squaredUpper (by positivity : 0 ≤ 2 * x)
  have denominator : 3 ≤ 2 * x * (1 - x⁻¹ ^ 2) := by nlinarith only [scaled, lower]
  obtain ⟨summable, total⟩ := trivialZero_absolute_sum x (by linarith)
  have normSummable : Summable (fun index : ℕ => ‖trivialZeroTerm x index‖) := by
    simpa only [Real.norm_eq_abs] using summable
  have comparison := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) denominator
  simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm normSummable).trans (total.trans comparison)

/-- Smoothed ψ difference from the actual integrated Perron formula under the manuscript's GRH. -/
theorem smoothedPsi_via_integrated [GeneralizedRiemannHypothesis]
    (x : ℝ) (width : ℕ) (widthLower : 1 ≤ width) (endpointLower : (width : ℝ) + 2 ≤ x) :
    |ψ x - x| ≤ width / 2 + 3.6 + 1.5 / width +
      √(x + width) * xiWindowZeroMass (2 * (x + width) / width) := by
  have widthPositive : 0 < (width : ℝ) := by exact_mod_cast (show 0 < width by omega)
  have leftEndpoint : 2 ≤ x - width := by linarith
  have centerEndpoint : 2 ≤ x := by linarith
  have xPositive : 0 < x := by linarith
  have rightEndpoint : 2 ≤ x + width := by linarith
  have rightAverage := (Schoenfeld.psi1_diff x width widthPositive.le).1
  have leftAverage := (Schoenfeld.psi1_diff (x - width) width widthPositive.le).2
  rw [sub_add_cancel] at leftAverage
  simp only [← integratedPsi_eq_psi1] at rightAverage leftAverage
  obtain ⟨constant, formula⟩ := IntegratedZetaPerron.integrated_psi_explicit
  rw [formula (x + width) (by linarith), formula x (by linarith)] at rightAverage
  rw [formula x (by linarith), formula (x - width) (by linarith)] at leftAverage
  simp only [← xiPerronTerm_eq] at rightAverage leftAverage
  have rightZero := xiPerron_re_difference (a := x) (b := x + width)
    (by linarith) (by linarith)
  have leftZero := xiPerron_re_difference (a := x - width) (b := x)
    (by linarith) (by linarith)
  rw [add_sub_cancel_left] at rightZero
  rw [show x - (x - width : ℝ) = width by ring] at leftZero
  have zetaMonotone : xiWindowZeroMass (2 * x / width) ≤
      xiWindowZeroMass (2 * (x + width) / width) := by
    apply xiWindowZeroMass_mono (by positivity)
    apply div_le_div_of_nonneg_right ?_ widthPositive.le
    linarith
  have leftZeroNonnegative := xiWindowZeroMass_nonneg (2 * x / width) (by positivity)
  have leftMajorant : (width : ℝ) * Real.sqrt x * xiWindowZeroMass (2 * x / width) ≤
      width * Real.sqrt (x + width) * xiWindowZeroMass (2 * (x + width) / width) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) widthPositive.le)
      zetaMonotone leftZeroNonnegative (mul_nonneg widthPositive.le (Real.sqrt_nonneg _))
  have leftResidual := abs_le.mp (trivialSeries_abs_le leftEndpoint)
  have centerResidual := abs_le.mp (trivialSeries_abs_le centerEndpoint)
  have rightResidual := abs_le.mp (trivialSeries_abs_le rightEndpoint)
  have logNonnegative : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_d4])
  have logUpper : Real.log (2 * π) ≤ 3.6 := by
    have logarithm := Real.log_le_log (by positivity : 0 < 2 * π)
      (show 2 * π ≤ (2 : ℝ)^3 by norm_num; linarith [Real.pi_lt_d4])
    rw [Real.log_pow] at logarithm
    norm_num at logarithm
    linarith [Real.log_two_lt_d9]
  have scaledLogLower := mul_nonneg widthPositive.le logNonnegative
  have scaledLogUpper := mul_le_mul_of_nonneg_left logUpper widthPositive.le
  have scaledError :
      (width : ℝ) * (width / 2 + 3.6 + 1.5 / width +
        √(x + width) * xiWindowZeroMass (2 * (x + width) / width)) =
      (width : ℝ)^2 / 2 + 3.6 * width + 1.5 +
        width * √(x + width) * xiWindowZeroMass (2 * (x + width) / width) := by
    field_simp [widthPositive.ne']
    <;> ring
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left ?_ widthPositive
    rw [mul_neg, scaledError]
    nlinarith only [leftAverage, (abs_le.mp leftZero).2, leftMajorant, leftResidual.1,
      centerResidual.2, scaledLogUpper]
  · apply le_of_mul_le_mul_left ?_ widthPositive
    rw [scaledError]
    nlinarith only [rightAverage, (abs_le.mp rightZero).1, rightResidual.1,
      centerResidual.2, scaledLogLower]

#print axioms xiWindowZeroMass_nonneg
#print axioms smoothedPsi_via_integrated

end

end ChenSections.PilotZetaSmoothing
