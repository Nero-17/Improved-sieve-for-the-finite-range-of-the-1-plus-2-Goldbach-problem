import ChenSections.MiddleRevisedRadialSeries
import ChenSections.SectionFour.Directed

open Real ChenSections.LowerRowProof ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

noncomputable section

/-- The fifth-order series estimate for the normalized short-gate integral. -/
def radialSeriesUpper (remainder cutoff : ℝ) : ℝ :=
  radialSeriesMoment remainder cutoff 1 + radialSeriesMoment remainder cutoff 3 / 3 +
    radialSeriesMoment remainder cutoff 5 / (5 * (1 - cutoff^2))

private def seriesMomentBound (remainder cutoff : ℚ) : (degree : ℕ) →
    Bound (radialSeriesMoment (remainder : ℝ) (cutoff : ℝ) degree)
  | 0 => (roundAt (logRational (remainder / (remainder - cutoff))) 14).transport (by
      simp only [radialSeriesMoment, Rat.cast_div, Rat.cast_sub])
  | degree + 1 => (((Bound.exact remainder).mul (seriesMomentBound remainder cutoff degree)).sub
      (Bound.exact (cutoff^(degree + 1) / (degree + 1 : ℕ)))).transport (by
        simp [radialSeriesMoment, Rat.cast_div, Rat.cast_pow])

private def seriesUpperBound (remainder cutoff : ℚ) : Bound (radialSeriesUpper (remainder : ℝ) (cutoff : ℝ)) :=
  let first := seriesMomentBound remainder cutoff 1
  let third := (seriesMomentBound remainder cutoff 3).divPos (Bound.exact 3)
  let fifth := (seriesMomentBound remainder cutoff 5).divPos (Bound.exact (5 * (1 - cutoff^2)))
  ((first.add third).add fifth).transport (by norm_num [radialSeriesUpper, Rat.cast_sub])

def upperSwitchSeriesNode (longGate : ℝ) : ℝ :=
  radialSeriesUpper (1 - 2 * longGate) ((1 - 2 * longGate - 337 / 3600) / (1 - 337 / 3600))

private def upperSwitchSeriesNodeBound (longGate : ℚ) : Bound (upperSwitchSeriesNode (longGate : ℝ)) :=
  (seriesUpperBound (1 - 2 * longGate) ((1 - 2 * longGate - 337 / 3600) / (1 - 337 / 3600))).transport (by
    unfold upperSwitchSeriesNode
    push_cast
    rfl)

/-- The numerical quantity used to bound the three-node mean at radius one. -/
def upperSwitchRadialSeries : ℝ :=
  upperSwitchSeriesNode (31 / 96) / 4 + upperSwitchSeriesNode (127 / 384) / 2 +
    upperSwitchSeriesNode (65 / 192) / 4

private def upperSwitchSeriesBound : Bound upperSwitchRadialSeries :=
  let first := (upperSwitchSeriesNodeBound (31 / 96)).divPos (Bound.exact 4)
  let center := (upperSwitchSeriesNodeBound (127 / 384)).divPos (Bound.exact 2)
  let last := (upperSwitchSeriesNodeBound (65 / 192)).divPos (Bound.exact 4)
  ((first.add center).add last).transport (by norm_num [upperSwitchRadialSeries])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upperSwitchRadialSeries_lt : upperSwitchRadialSeries < 0.276287 := by
  have valid : upperSwitchSeriesBound.valid = true := by decide +kernel
  have checked : upperSwitchSeriesBound.hi < (0.276287 : ℚ) := by decide +kernel
  have upper := (Rat.cast_lt (K := ℝ)).mpr checked
  norm_num at upper ⊢
  exact (upperSwitchSeriesBound.sound valid).2.trans_lt upper

#print axioms upperSwitchRadialSeries_lt

end

end ChenSections.MiddleRevised
