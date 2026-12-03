import SprintTailOrdinaryLowAbel
import SprintTailOrdinaryCutoffReciprocal
import SprintCentralAbelHighActual

namespace UnifiedSievePilot

open ChenSections ChenSections.LowerRowProof ChenSections.MiddleRevised Finset MeasureTheory Real Set
open scoped Classical

noncomputable section

private theorem tail_gate_inverse_le {x : ℝ} (above : 26.25 ≤ x) :
    (exp x - 1)⁻¹ ≤ (0.00000000002 : ℝ) := by
  have lower := sprintTailOrdinaryCutoffExp_large above
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (by linarith only [lower])).mpr
  linarith only [lower]

private theorem tail_shortHarmonic_defect [GeneralizedRiemannHypothesis] {x : ℝ}
    (above : exp 26.25 ≤ x) :
    |centralHarmonicPrefix x - log (log x) - meisselMertensConstant| ≤ 0.0000069 := by
  have positive := (exp_pos _).trans_le above
  have large := (le_log_iff_exp_le positive).mpr above
  simpa only [exp_log positive] using sprintTailOrdinaryCutoffPrefix_error large

private theorem tail_harmonic_suffix [GeneralizedRiemannHypothesis] {start stop : ℝ}
    (above : exp 26.25 ≤ start) (ordered : start ≤ stop) :
    reciprocalPrimeMass start stop ≤ log (log stop) - log (log start) + 0.0000138 := by
  have lower := (abs_le.mp (tail_shortHarmonic_defect above)).1
  have upper := (abs_le.mp (tail_shortHarmonic_defect (above.trans ordered))).2
  rw [centralHarmonicPrefix_add_mass ordered] at upper
  linarith only [lower, upper]

/-- At the late cutoff the large-argument Mertens estimate is available on
both sides of every low suffix. -/
theorem sprintTailOrdinaryLowAbel_sharp [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryLocalDensity N mark *
        tailClassicalMarkNumerator (log (mark : ℝ) / log (N : ℝ))) / 2 ≤
      (∫ mark in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark) + 0.000011 := by
  have positive : 0 < log (N : ℝ) := by linarith only [tail]
  have baseLarge : 26.25 ≤ (3 / 32) * log (N : ℝ) := by linarith only [tail]
  have cutoffLarge : (2 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
    linarith only [sprintTailOrdinaryCutoffExp_large baseLarge]
  obtain ⟨openSuffix, closedSuffix⟩ := centralMarkedPrimeMeasure_suffixes_of_harmonic_twoThirds
    (N := N) (harmonicFee := 0.0000138) positive cutoffLarge
    (fun _ inside => tail_harmonic_suffix ((exp_le_exp.mpr baseLarge).trans inside.1) inside.2)
  have feeNN : 0 ≤ (0.0000138 + (2 / 3 : ℝ) *
      (1 / (exp ((3 / 32) * log (N : ℝ)) - 1))) / 2 := by
    have denom : 0 < exp ((3 / 32) * log (N : ℝ)) - 1 := by linarith only [cutoffLarge]
    positivity
  have estimate := sprintTailOrdinaryLowAbel_of_suffixes positive feeNN openSuffix closedSuffix
  have gate := tail_gate_inverse_le baseLarge
  simp only [one_div] at estimate
  linarith only [estimate, gate]

private theorem tail_density_at_highGate {x : ℝ} (above : 73.5 ≤ x) :
    x * exp (-x / 2) ≤ 0.000000001 := by
  have tangent := add_one_le_exp ((x - 73.5) / 2)
  have growth : x ≤ 73.5 * exp ((x - 73.5) / 2) := by linarith only [above, tangent]
  have transported := mul_le_mul_of_nonneg_right growth (exp_pos (-x / 2)).le
  rw [mul_assoc, ← exp_add, show (x - 73.5) / 2 + -x / 2 = -36.75 by ring] at transported
  have lower := sprintTailOrdinaryCutoffExp_large (logCutoff := 36.75) (by norm_num)
  have evaluated : (73.5 : ℝ) * exp (-36.75) ≤ 0.000000001 := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) lower).trans (by norm_num)
  exact transported.trans evaluated

/-- The high mark Abel fee is below one ten-millionth at the late cutoff. -/
theorem sprintTailOrdinaryHighAbel_sharp [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    (1.78108 * (3 / 32)) * (∑ mark ∈ ordinaryPrunedHighMarkIndices N,
        sprintTailHighMarkKernel (log (N : ℝ)) mark) ≤ sprintTailHighMarkPrincipal + 0.0000001 := by
  have markGate : 73.5 ≤ (21 / 80) * log (N : ℝ) := by linarith only [tail]
  have price := centralHighMark_weightedReciprocals (N := N) (by linarith only [tail])
  have density := tail_density_at_highGate markGate
  have gate := tail_gate_inverse_le (show 26.25 ≤ (21 / 80) * log (N : ℝ) by linarith only [markGate])
  nlinarith only [price, density, gate]

#print axioms sprintTailOrdinaryLowAbel_sharp
#print axioms sprintTailOrdinaryHighAbel_sharp

end

end UnifiedSievePilot
