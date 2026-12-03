import ChenSections.MiddleRevisedRadialDensity
import ChenSections.SectionFour.Directed

open Real ChenSections.LowerRowProof ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

noncomputable section

/-- The sum of the three boundary densities for one short gate and two equal long gates. -/
def radialBoundary (total shortGate longGate : ℝ) : ℝ :=
  (longGateDensity (total - shortGate) longGate longGate +
    2 * longGateDensity (total - longGate) shortGate longGate) / 4

/-- The combination of boundary densities for the three nodes of the upper switch. -/
def upperSwitchRadialBoundary (total : ℝ) : ℝ :=
  radialBoundary total (337 / 3600) (31 / 96) / 4 +
    radialBoundary total (337 / 3600) (127 / 384) / 2 +
    radialBoundary total (337 / 3600) (65 / 192) / 4

private def densityBound (total left right : ℚ) (supported : left + right < total) :
    Bound (longGateDensity (total : ℝ) (left : ℝ) (right : ℝ)) :=
  let ratio := (total - left) * (total - right) / (left * right)
  let enclosure := roundAt (logRational ratio) 14
  (enclosure.divPos (Bound.exact total)).transport (by
    dsimp [ratio]
    have supportedReal : (left : ℝ) + (right : ℝ) < total := by exact_mod_cast supported
    simp only [longGateDensity, ite_eq_left supportedReal, Rat.cast_div, Rat.cast_mul, Rat.cast_sub])

private def boundaryBound (total shortGate longGate : ℚ) (supported : shortGate + 2 * longGate < total) :
    Bound (radialBoundary (total : ℝ) (shortGate : ℝ) (longGate : ℝ)) :=
  let first := densityBound (total - shortGate) longGate longGate (by linarith)
  let other := densityBound (total - longGate) shortGate longGate (by linarith)
  ((first.add ((Bound.exact 2).mul other)).divPos (Bound.exact 4)).transport (by
    norm_num [radialBoundary, Rat.cast_sub])

private def upperSwitchBoundaryBound (total : ℚ) (minimumTotal : 24 / 25 ≤ total) :
    Bound (upperSwitchRadialBoundary (total : ℝ)) :=
  let low := boundaryBound total (337 / 3600) (31 / 96) (by linarith)
  let center := boundaryBound total (337 / 3600) (127 / 384) (by linarith)
  let high := boundaryBound total (337 / 3600) (65 / 192) (by linarith)
  (((low.divPos (Bound.exact 4)).add (center.divPos (Bound.exact 2))).add
    (high.divPos (Bound.exact 4))).transport (by norm_num [upperSwitchRadialBoundary, Rat.cast_div])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upperSwitchRadialBoundary_at_one :
    1.67959 < upperSwitchRadialBoundary 1 ∧ upperSwitchRadialBoundary 1 < 1.67960 := by
  let enclosure := upperSwitchBoundaryBound 1 (by norm_num)
  have valid : enclosure.valid = true := by decide +kernel
  have below : (1.67959 : ℚ) < enclosure.lo := by decide +kernel
  have above : enclosure.hi < (1.67960 : ℚ) := by decide +kernel
  obtain ⟨lower, upper⟩ := enclosure.sound valid
  refine ⟨?_, ?_⟩
  · have value := (Rat.cast_lt (K := ℝ)).mpr below
    norm_num at value lower ⊢
    exact value.trans_le lower
  · have value := (Rat.cast_lt (K := ℝ)).mpr above
    norm_num at value upper ⊢
    exact upper.trans_lt value

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upperSwitchRadialBoundary_at_cutoff : 1.58216 < upperSwitchRadialBoundary 0.96 := by
  let enclosure := upperSwitchBoundaryBound (24 / 25) (by norm_num)
  have valid : enclosure.valid = true := by decide +kernel
  have below : (1.58216 : ℚ) < enclosure.lo := by decide +kernel
  have value := (Rat.cast_lt (K := ℝ)).mpr below
  have lower := (enclosure.sound valid).1
  norm_num at value lower ⊢
  exact value.trans_le lower

#print axioms upperSwitchRadialBoundary_at_one
#print axioms upperSwitchRadialBoundary_at_cutoff

end

end ChenSections.MiddleRevised
