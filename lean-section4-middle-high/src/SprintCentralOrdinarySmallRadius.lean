import SprintCentralOrdinarySmallNormalizer
import SprintCentralOrdinarySquareRadius
import SprintTailOrdinarySquareGeometry
import ChenSections.EulerGamma

namespace UnifiedSievePilot

open Real Finset ChenSections

private theorem centralOrdinary_smallNormalizer_scalar {length : ℝ} (lower : 90 ≤ length) :
    log length - 2 * log (1.46 : ℝ) - (0.5 - 0.485655) * length ≤ 2.49 := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have tangent := log_le_sub_one_of_pos (div_pos lengthPositive (by norm_num : (0 : ℝ) < 90))
  rw [log_div lengthPositive.ne' (by norm_num)] at tangent
  have endpoint : log (90 : ℝ) - 2 * log (1.46 : ℝ) ≤ 3.78 := by
    have transfer : log (90 / (1.46 : ℝ)^2) = log 90 - 2 * log (1.46 : ℝ) := by
      rw [log_div (by norm_num) (by norm_num), log_pow]
      norm_num
    rw [← transfer]
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have bound := Real.sum_le_exp_of_nonneg (x := (3.78 : ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ, Nat.factorial] at bound
    linarith only [bound]
  linarith only [tangent, endpoint, lower]

private theorem centralOrdinary_smallNormalizer_cutoff {length : ℝ} (lower : 90 ≤ length) :
    (835 : ℝ) ≤ exp ((3 / 32) * length) := by
  have bound := Real.sum_le_exp_of_nonneg (x := (135 / 16 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at bound
  exact (show (835 : ℝ) ≤ exp (135 / 16) by linarith only [bound]).trans
    (exp_le_exp.mpr (by linarith only [lower]))

/-- Small radii give the stronger physical denominator level used in
the initial part of the central range. -/
theorem centralOrdinary_smallMarkedNormalizer {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (small : ordinaryMarkedSquareRadius (log (N : ℝ)) mark < 835) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
      (exp ((3 / 32) * length)) := by
  intro length
  let radius := ordinaryMarkedSquareRadius length mark
  let mass := sprintChordSquareNormalizer radius (exp ((3 / 32) * length))
  have positive : 0 < length := by dsimp only [length]; linarith only [lower]
  have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
  have prime := markInfo.1
  have left := (lt_of_not_ge (mem_filter.mp member).2).le
  have upper := log_le_log (Nat.cast_pos.mpr prime.pos) markInfo.2.2
  rw [log_exp] at upper
  have geometry := sprintCentralOrdinarySquareRadius_geometry lower left markInfo.2.2
  rw [← sprintTailOrdinarySquareRadius_eq positive prime.pos] at geometry
  have radiusLower : (200 : ℝ) ≤ radius := geometry.1.le
  have radiusLog : log radius = length / 4 - log (mark : ℝ) / 2 + log 1.46 - log length / 2 := by
    unfold radius
    rw [sprintTailOrdinarySquareRadius_eq positive prime.pos]
    unfold sprintTailOrdinarySquareRadius
    rw [log_div (by positivity) (sqrt_pos.mpr positive).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_sqrt positive.le]
    ring
  have certified : 2 * log radius + 2.49 ≤ 7.01 * mass :=
    centralOrdinary_smallSquareNormalizer ⟨radiusLower, small⟩
      (centralOrdinary_smallNormalizer_cutoff lower)
  have positiveMass : 0 ≤ mass :=
    (sprintChordSquareNormalizer_pos (by linarith only [radiusLower] : (1 : ℝ) < radius)).le
  have coefficient : (7.01 : ℝ) ≤ (2 * exp eulerMascheroniConstant * 0.73828125) / (3 / 8) := by
    have gamma := EulerGamma.exp_gamma_bounds.1.le
    linarith only [gamma]
  have scaled := mul_le_mul_of_nonneg_right coefficient positiveMass
  have target : (0.485655 : ℝ) * length - log (mark : ℝ) ≤
        ((2 * exp eulerMascheroniConstant * 0.73828125) / (3 / 8)) * mass := by
    linarith only [centralOrdinary_smallNormalizer_scalar lower, radiusLog, certified, scaled]
  have denominator : 0 < 2 * exp eulerMascheroniConstant * (0.73828125 : ℝ) := by positivity
  apply (div_le_iff₀ denominator).mpr
  have expanded : (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) =
      (3 / 8) * (0.485655 * length - log (mark : ℝ)) := by field_simp [positive.ne']
  rw [expanded]
  convert mul_le_mul_of_nonneg_left target (by norm_num : (0 : ℝ) ≤ 3 / 8) using 1
  ring

#print axioms centralOrdinary_smallMarkedNormalizer

end UnifiedSievePilot
