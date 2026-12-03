import SwitchedSpacingAbel
import SwitchedSpacingRescale

namespace UnifiedSievePilot

open Real Finset MeasureTheory Set

private theorem switchedSpacingPrimeCount_mono : Monotone switchedSpacingPrimeCount := by
  intro a b ordered
  unfold switchedSpacingPrimeCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p member
  obtain ⟨interval, prime⟩ := Finset.mem_filter.mp member
  obtain ⟨nonnegative, bound⟩ := Finset.mem_Icc.mp interval
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨nonnegative, bound.trans (Nat.floor_mono ordered)⟩, prime⟩

set_option maxHeartbeats 2000000 in
/-- The Abel upper bound with the exact signed subtraction, expressed in the
short logarithmic coordinate. `countLower` may be zero if the left endpoint
subtraction is discarded. -/
theorem switchedSpacing_abel_bound {start upper length countUpper countLower : ℝ}
    (startPositive : 0 < start) (ordered : start ≤ upper) (lengthPositive : 0 < length)
    (countUpperNonneg : 0 ≤ countUpper)
    (primeUpper : ∀ t ∈ Set.Icc (exp (start * length)) (exp (upper * length)),
      switchedSpacingPrimeCount t ≤ countUpper * t / log t)
    (primeLower : countLower * exp (start * length) / (start * length) ≤
      switchedSpacingPrimeCount (exp (start * length))) :
    let first := exp (start * length)
    let last := exp (upper * length)
    let tail := exp (-(upper - start) * length / 2)
    2 / last * (∑ p ∈ (Finset.Ioc ⌊first⌋₊ ⌊last⌋₊).filter Nat.Prime, (√last / √(p : ℝ) - 1)) ≤
      countUpper * (∫ v in 0..(upper - start), exp (-length * v / 2) / (upper - v)) -
        2 * countLower * tail * (1 - tail) / (start * length) := by
  intro first last tail
  have endpoints : first ≤ last := exp_le_exp.mpr (mul_le_mul_of_nonneg_right ordered lengthPositive.le)
  have firstAbove : 1 < first := by
    dsimp [first]
    rw [← exp_zero]
    exact exp_lt_exp.mpr (mul_pos startPositive lengthPositive)
  have lastPos : 0 < last := exp_pos _
  have rootLastPos : 0 < √last := Real.sqrt_pos.mpr lastPos
  let weight (t : ℝ) := (2 / last) * (√last / (2 * t * √t))
  let density (t : ℝ) := 1 / (√last * √t * log t)
  have contSqrt : ContinuousOn (fun t : ℝ => √t) (Set.Icc first last) := continuous_sqrt.continuousOn
  have countWeightCont : ContinuousOn weight (Set.Icc first last) := by
    have denominatorCont : Continuous (fun t : ℝ => 2 * t * √t) := by fun_prop
    have denomNotZero (t : ℝ) (member : t ∈ Set.Icc first last) : 2 * t * √t ≠ 0 := by
      have positive : 0 < t := by linarith [member.1]
      exact (mul_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) positive) (Real.sqrt_pos.mpr positive)).ne'
    exact continuousOn_const.mul (continuousOn_const.div denominatorCont.continuousOn denomNotZero)
  have densityCont : ContinuousOn density (Set.Icc first last) := by
    have logCont : ContinuousOn log (Set.Icc first last) := by
      intro t member
      have positive : 0 < t := by linarith [member.1]
      exact (continuousAt_log positive.ne').continuousWithinAt
    have denomNotZero (t : ℝ) (member : t ∈ Set.Icc first last) : √last * √t * log t ≠ 0 := by
      have positive : 1 < t := firstAbove.trans_le member.1
      exact (mul_pos (mul_pos rootLastPos (Real.sqrt_pos.mpr (by linarith))) (Real.log_pos positive)).ne'
    exact continuousOn_const.div ((continuousOn_const.mul contSqrt).mul logCont) denomNotZero
  have leftIntegrable : IntervalIntegrable (fun t => switchedSpacingPrimeCount t * weight t) volume first last := by
    apply switchedSpacingPrimeCount_mono.intervalIntegrable.mul_continuousOn
    rwa [Set.uIcc_of_le endpoints]
  have rightIntegrable : IntervalIntegrable (fun t => countUpper * density t) volume first last := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le endpoints]
    exact continuousOn_const.mul densityCont
  have realUpper : (∫ t in first..last, switchedSpacingPrimeCount t * weight t) ≤
      ∫ t in first..last, countUpper * density t := by
    apply intervalIntegral.integral_mono_on endpoints leftIntegrable rightIntegrable
    intro t member
    have tPos : 0 < t := by linarith [member.1]
    have rootPos : 0 < √t := Real.sqrt_pos.mpr tPos
    have logPos : 0 < log t := Real.log_pos (firstAbove.trans_le member.1)
    have constFactor : (2 / last) * √last / 2 = 1 / √last := by
      field_simp [lastPos.ne', rootLastPos.ne']
      nlinarith [Real.sq_sqrt lastPos.le]
    have normalizedWeight : weight t = 1 / √last / (t * √t) := by
      calc
        _ = ((2 / last) * √last / 2) / (t * √t) := by dsimp [weight]; ring
        _ = _ := by rw [constFactor]
    have algebra : (countUpper * t / log t) * weight t = countUpper * density t := by
      rw [normalizedWeight]
      dsimp [density]
      field_simp [tPos.ne', rootPos.ne', logPos.ne', rootLastPos.ne']
    exact (mul_le_mul_of_nonneg_right (primeUpper t member) (by dsimp [weight]; positivity)).trans_eq algebra
  have splitIntegral : 2 / last * (∫ t in first..last, √last / (2 * t * √t) * switchedSpacingPrimeCount t) =
      ∫ t in first..last, switchedSpacingPrimeCount t * weight t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [weight]
    ring
  have integralBound := realUpper
  rw [← splitIntegral, intervalIntegral.integral_const_mul] at integralBound
  rw [switchedSpacing_rescale startPositive ordered lengthPositive] at integralBound
  have rootFirstPos : 0 < √first := Real.sqrt_pos.mpr (by linarith)
  have boundaryNonneg : 0 ≤ √last / √first - 1 := sub_nonneg.mpr
    ((one_le_div rootFirstPos).mpr (Real.sqrt_le_sqrt endpoints))
  have boundary := mul_le_mul_of_nonneg_left primeLower boundaryNonneg
  have scaledBoundary := mul_le_mul_of_nonneg_left boundary (show 0 ≤ 2 / last by positivity)
  have boundaryFactor : 2 / last * ((√last / √first - 1) *
      (countLower * exp (start * length) / (start * length))) =
      2 * countLower * tail * (1 - tail) / (start * length) := by
    have ratio : √first / √last = tail := by
      dsimp [first, last, tail]
      rw [switchedSqrt_exp, switchedSqrt_exp, ← Real.exp_sub]
      congr 1
      ring
    have ratioSquare : first / last = (√first / √last) ^ 2 := by
      rw [div_pow, Real.sq_sqrt lastPos.le, Real.sq_sqrt (by linarith : 0 ≤ first)]
    calc
      _ = (2 * countLower) * ((√last / √first - 1) * (first / last)) / (start * length) := by
        change (2 / last) * ((√last / √first - 1) * (countLower * first / (start * length))) = _
        ring
      _ = _ := by
        rw [ratioSquare, ← ratio]
        field_simp [rootFirstPos.ne', rootLastPos.ne', startPositive.ne', lengthPositive.ne']
        <;> ring
  rw [boundaryFactor] at scaledBoundary
  rw [switchedSpacing_primeSum_eq_abel (by linarith : 0 < first) endpoints, mul_sub]
  exact sub_le_sub integralBound scaledBoundary

#print axioms switchedSpacing_abel_bound

end UnifiedSievePilot
