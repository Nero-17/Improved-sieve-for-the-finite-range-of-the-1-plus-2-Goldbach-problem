import SprintCentralSwitchedShortIntegral
import SprintCentralSwitchedShortHigh
import SprintCentralSwitchedRadial
import SprintCentralSwitchedPhysical
import SprintCentralSieveSwitchBudget

namespace UnifiedSievePilot

open Real Set MeasureTheory ChenSections ChenSections.SectionFour
open private ChenSections.SectionFour.upperShortDiagonalWeight_at_start_le_third
  from RevisedUpperShortLateDiscrepancy

noncomputable section

private theorem centralSwitched_exponential_gates :
    (24588 : ℝ) > exp 10.1 ∧ (592900 : ℝ) < exp (upperShortStart 143) ∧
    (67.52 : ℝ) ≤ exp (8.425 / 2) ∧ (156 : ℝ) ≤ exp (10.1 / 2) ∧
    (217 : ℝ) ≤ exp (10.76 / 2) ∧ (437 : ℝ) ≤ exp (12.16 / 2) := by
  have first := (ordinaryRationalExp_sound (argument := (10.1 : ℚ)) (scale := 16)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have second := (ordinaryRationalExp_sound (argument := ((337 / 3600) * 143 : ℚ)) (scale := 16)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have third := (ordinaryRationalExp_sound (argument := (8.425 / 2 : ℚ)) (scale := 8)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have fourth := (ordinaryRationalExp_sound (argument := (10.1 / 2 : ℚ)) (scale := 8)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have fifth := (ordinaryRationalExp_sound (argument := (10.76 / 2 : ℚ)) (scale := 8)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have sixth := (ordinaryRationalExp_sound (argument := (12.16 / 2 : ℚ)) (scale := 8)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial, upperShortStart,
    upperShortAlpha] at first second third fourth fifth sixth ⊢
  exact ⟨by linarith only [first], by linarith only [second], by linarith only [third],
    by linarith only [fourth], by linarith only [fifth], by linarith only [sixth]⟩

private theorem centralSwitched_closedShort_empty {length radius gate : ℝ}
    (positive : 0 < length) (outside : radius < upperShortAlpha + 2 * gate) :
    upperClosedShortDiagonalError length radius gate = 0 := by
  have reversed : upperShortFinish length radius gate < upperShortStart length := by
    unfold upperShortFinish upperShortStart
    rw [mul_comm upperShortAlpha]
    exact mul_lt_mul_of_pos_left (by linarith only [outside]) positive
  have empty : (Finset.Icc ⌈exp (upperShortStart length)⌉₊
      ⌊exp (upperShortFinish length radius gate)⌋₊).filter Nat.Prime = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro prime member
    have dates := Finset.mem_Icc.mp (Finset.mem_filter.mp member).1
    have left := Nat.ceil_le.mp dates.1
    have right := (Nat.le_floor_iff (exp_pos _).le).mp dates.2
    exact (not_le_of_gt (exp_lt_exp.mpr reversed)) (left.trans right)
  simp [upperClosedShortDiagonalError, upperClosedShortPrimeColumn, empty,
    Set.Ioc_eq_empty_of_le reversed.le]

private theorem centralSwitched_closedShort_early [GeneralizedRiemannHypothesis]
    {length radius gate : ℝ} (lower : 90 ≤ length) (radiusLe : radius ≤ 1)
    (gateIn : gate ∈ Icc (31 / 96 : ℝ) (65 / 192))
    (cutoffSmall : exp (upperShortStart length) ≤ 592900) :
    length * upperClosedShortDiagonalError length radius gate ≤ 0.018033 := by
  have positive : 0 < length := by linarith only [lower]
  have gateLower : upperShortLongGate ≤ gate := gateIn.1
  have gatePositive : 0 < gate := lt_of_lt_of_le (by norm_num) gateIn.1
  by_cases support : upperShortAlpha + 2 * gate ≤ radius
  swap
  · rw [centralSwitched_closedShort_empty positive (lt_of_not_ge support), mul_zero]
    norm_num
  let start := upperShortStart length
  let weight := upperShortDiagonalWeight length radius gate start
  let discrepancy := shortReciprocalPrefixBefore (exp start) - log start - (0.26157 : ℝ)
  have cutoffLarge : (4559 : ℝ) ≤ exp start :=
    (log_le_iff_le_exp (by norm_num)).mp (centralShortGate_log_lower lower)
  have basicPrice {base expLower budget : ℝ} (basePositive : 0 < base) (baseUpper : base ≤ 13.3)
      (startLower : base ≤ start) (expPositive : 0 < expLower) (expBound : expLower ≤ exp (base / 2))
      (scalar : (1 / (4 * upperShortLongGate ^ 2)) *
        ((4 / base) * (1 / expLower - 1 / 1590) - 0.000058 * (14.74 - base) + 0.00098034) ≤ budget) :
      length * (∫ u in start..upperShortFinish length radius gate,
        upperShortDiagonalSlope length radius gate u * upperShortLogDefect 0.26157 u) ≤ budget :=
    (centralSwitched_shortIntegral_le positive gateLower radiusLe support
      ((by norm_num : (4500 : ℝ) ≤ 4559).trans cutoffLarge) cutoffSmall
      basePositive baseUpper startLower expPositive expBound).trans scalar
  have identity := upperClosedShortDiagonalError_eq_signed (constant := (0.26157 : ℝ))
    positive gateLower radiusLe support
  have weightNonnegative : 0 ≤ weight := upperShortDiagonalWeight_nonneg gatePositive
  have weightAtMost : weight ≤ 1 / 3 :=
    ChenSections.SectionFour.upperShortDiagonalWeight_at_start_le_third positive gateLower gateIn.2 radiusLe
  have join {boundary integral : ℝ}
      (left : length * (-weight * discrepancy) ≤ boundary)
      (right : length * (∫ u in start..upperShortFinish length radius gate,
        upperShortDiagonalSlope length radius gate u * upperShortLogDefect 0.26157 u) ≤ integral)
      (total : boundary + integral ≤ 0.018033) :
      length * upperClosedShortDiagonalError length radius gate ≤ 0.018033 := by
    rw [identity, mul_add]
    exact (add_le_add left right).trans total
  obtain ⟨atTen, at143, atEight, atTenAgain, atEleven, atTwelve⟩ := centralSwitched_exponential_gates
  rcases le_or_gt (exp start) (24588 : ℝ) with early | afterEarly
  · have signed := centralShortPrefixBefore_positive cutoffLarge early
    rw [log_exp] at signed
    have nonnegative : 0 ≤ discrepancy := by unfold discrepancy; linarith only [signed]
    have boundary : length * (-weight * discrepancy) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos positive.le (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr weightNonnegative) nonnegative)
    have startLower : (8.425 : ℝ) ≤ start := by
      unfold start upperShortStart upperShortAlpha
      linarith only [lower]
    have price := basicPrice (budget := 0.0177) (by norm_num) (by norm_num)
      startLower (by norm_num) atEight (by norm_num [upperShortLongGate])
    exact join boundary price (by norm_num)
  have finite := UpperShortMiddleCertificate.middleShortPrefixBefore_defect_ge
    ((by norm_num : (24587 : ℝ) ≤ 24588).trans afterEarly.le) cutoffSmall
  simp only [log_exp] at finite
  have negative : -discrepancy ≤ 0.00025 := by
    unfold discrepancy
    linarith only [finite]
  have boundary : -weight * discrepancy ≤ (1 / 3) * 0.00025 := by
    rw [neg_mul, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left negative weightNonnegative).trans
      (mul_le_mul_of_nonneg_right weightAtMost (by norm_num))
  have scaledBoundary := mul_le_mul_of_nonneg_left boundary positive.le
  rcases le_or_gt length 115 with first | afterFirst
  · have startLower : (10.1 : ℝ) ≤ start :=
      (exp_le_exp.mp ((le_of_lt atTen).trans afterEarly.le))
    have price := basicPrice (budget := 0.00725) (by norm_num) (by norm_num)
      startLower (by norm_num) atTenAgain (by norm_num [upperShortLongGate])
    have left := scaledBoundary.trans (by linarith only [first] :
      length * ((1 / 3) * 0.00025) ≤ 115 * ((1 / 3) * 0.00025))
    exact join left
      price (by norm_num)
  rcases le_or_gt length 130 with second | afterSecond
  · have startLower : (10.76 : ℝ) ≤ start := by
      unfold start upperShortStart upperShortAlpha
      linarith only [afterFirst]
    have price := basicPrice (budget := 0.0054) (by norm_num) (by norm_num)
      startLower (by norm_num) atEleven (by norm_num [upperShortLongGate])
    have left := scaledBoundary.trans (by linarith only [second] :
      length * ((1 / 3) * 0.00025) ≤ 130 * ((1 / 3) * 0.00025))
    exact join left
      price (by norm_num)
  have until143 : length ≤ 143 := by
    have compare := exp_lt_exp.mp (cutoffSmall.trans_lt at143)
    unfold upperShortStart upperShortAlpha at compare
    linarith only [compare]
  have startLower : (12.16 : ℝ) ≤ start := by
    unfold start upperShortStart upperShortAlpha
    linarith only [afterSecond]
  have price := basicPrice (budget := 0.00336) (by norm_num) (by norm_num)
    startLower (by norm_num) atTwelve (by norm_num [upperShortLongGate])
  have left := scaledBoundary.trans (by linarith only [until143] :
    length * ((1 / 3) * 0.00025) ≤ 143 * ((1 / 3) * 0.00025))
  exact join left price (by norm_num)

/-- All actual closed diagonal short columns needed by the middle switched
radial principal. -/
theorem centralSwitched_shortColumn_le [GeneralizedRiemannHypothesis] {length radius gate : ℝ}
    (lower : 90 ≤ length) (upper : length ≤ 285) (radiusLe : radius ≤ 1)
    (gateIn : gate ∈ Icc (31 / 96 : ℝ) (65 / 192)) :
    length * upperClosedShortDiagonalError length radius gate ≤ 0.018033 := by
  rcases le_or_gt (exp (upperShortStart length)) (592900 : ℝ) with finite | high
  · exact centralSwitched_closedShort_early lower radiusLe gateIn finite
  · exact centralSwitched_shortColumn_high lower upper radiusLe gateIn high

/-- Actual central switched physical Selberg bound under GRH. -/
theorem centralSwitched_core_le_price [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285) :
    switchedCoreScore N ⌊switchedRadius (log (N : ℝ))⌋₊ ≤
      centralSwitchedPrice (log (N : ℝ)) *
        (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N) := by
  exact centralSwitched_core_le_price_of_volume_and_radial lower
    (centralSwitched_allActiveVolume_lower lower)
    (centralSwitched_rawWide_le_of_actual_shortColumn lower
      (fun _ radiusLe _ gateIn => centralSwitched_shortColumn_le lower upper radiusLe gateIn))

theorem centralSwitched_actual_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285) :
    actualSwitchedScore N ≤
      (centralSwitchedPrice (log (N : ℝ)) + 1 / (10 : ℝ) ^ 18) * sieveScale N +
        sampleOmittedRefund N := by
  obtain ⟨nonnegative, bound⟩ := central_switched_price_bounds lower
  exact central_switched_physical_budget lower nonnegative bound
    (centralSwitched_core_le_price lower upper)

#print axioms centralSwitched_shortColumn_le
#print axioms centralSwitched_core_le_price
#print axioms centralSwitched_actual_le

end

end UnifiedSievePilot
