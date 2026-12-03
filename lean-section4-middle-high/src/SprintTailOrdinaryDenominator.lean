import SprintTailOrdinaryCutoffMass
import SprintTailOrdinaryDenominatorScalar
import SprintTailOrdinarySquareGeometry

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The physical large-height normalization follows from the single
harmonic charge for the factors above the ordinary cutoff. -/
theorem sprintTailOrdinaryNormalizer_of_cutoffPrice {N mark : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (cutoff : let length := log (N : ℝ)
      let radius := ordinaryMarkedSquareRadius length mark
      sprintTailOrdinaryOmittedSquareMass radius (exp ((3 / 32) * length)) ≤
        sprintTailOrdinaryCutoffPrice length (log radius)) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.48381 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.740) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
      (exp ((3 / 32) * length)) := by
  intro length
  let radius := ordinaryMarkedSquareRadius length mark
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [tail]
  have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
  have markPrime := markInfo.1
  have markPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markPrime.pos
  have markHigh := lt_of_not_ge (mem_filter.mp member).2
  have markLower : (21 / 80) * length ≤ log (mark : ℝ) := ((lt_log_iff_exp_lt markPositive).mpr markHigh).le
  have markUpper := log_le_log markPositive markInfo.2.2
  rw [log_exp] at markUpper
  have radiusEq := sprintTailOrdinarySquareRadius_eq lengthPositive markPrime.pos
  have radiusLarge : (1000000 : ℝ) ≤ radius := by
    unfold radius
    rw [radiusEq]
    exact sprintTailOrdinarySquareRadius_large tail markPrime.pos markInfo.2.2
  have logLower : (19.5 : ℝ) ≤ log radius := by
    unfold radius
    rw [radiusEq]
    exact sprintTailOrdinarySquareRadius_logStrong tail markPrime.pos markInfo.2.2
  have logRadius : log radius = length / 4 - log (mark : ℝ) / 2 + log 1.46 - log length / 2 := by
    unfold radius
    rw [radiusEq]
    unfold sprintTailOrdinarySquareRadius
    rw [log_div (by positivity) (sqrt_pos.mpr lengthPositive).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_sqrt lengthPositive.le]
    ring
  have scalar := sprintTailOrdinaryNormalizer_scalar tail markLower
  dsimp only at scalar
  rw [← logRadius] at scalar
  have mass := sprintTailOrdinaryNormalizer_lower_of_omitted (ceiling := exp ((3 / 32) * length)) radiusLarge logLower
  have gamma := EulerGamma.exp_gamma_bounds.1.le
  calc
    _ = ((3 / 8 : ℝ) * (0.48381 * length - log (mark : ℝ))) /
        (2 * exp eulerMascheroniConstant * 0.740) := by
      field_simp [lengthPositive.ne', (exp_pos eulerMascheroniConstant).ne']
      <;> ring
    _ ≤ ((3 / 8 : ℝ) * (0.48381 * length - log (mark : ℝ))) /
        (2 * 1.78107 * 0.740) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (by linarith only [markUpper,lengthPositive])) (by norm_num)
      linarith only [gamma]
    _ = (0.48381 * length - log (mark : ℝ)) / 7.0292896 := by ring
    _ ≤ _ := scalar.trans ((sub_le_sub_left cutoff _).trans mass)

#print axioms sprintTailOrdinaryNormalizer_of_cutoffPrice

end

end UnifiedSievePilot
