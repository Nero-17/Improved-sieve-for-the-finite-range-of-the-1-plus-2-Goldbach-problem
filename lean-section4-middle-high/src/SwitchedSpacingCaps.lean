import SwitchedSpectralConstants
import SwitchedSpacingChord

namespace UnifiedSievePilot

open Real

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem shortExpFirstMid :
    0.1332949452 ≤ exp (-(46.43 : ℝ) * (25 / 288) / 2) ∧
      exp (-(46.43 : ℝ) * (25 / 288) / 2) ≤ 0.1332949455 := by
  have check := switchedSpectralNegativeExp_interval (x := (46.43 : ℚ) * 25 / 576)
    (lower := 0.1332949452) (upper := 0.1332949455)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at check ⊢
  exact check

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem shortExpFirstEnd :
    0.0177675423 ≤ exp (-(46.43 : ℝ) * (25 / 144) / 2) ∧
      exp (-(46.43 : ℝ) * (25 / 144) / 2) ≤ 0.0177675426 := by
  have check := switchedSpectralNegativeExp_interval (x := (46.43 : ℚ) * 25 / 288)
    (lower := 0.0177675423) (upper := 0.0177675426)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at check ⊢
  exact check

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem shortExpSecondMid :
    0.3650958028 ≤ exp (-(46.43 : ℝ) * (25 / 576) / 2) ∧
      exp (-(46.43 : ℝ) * (25 / 576) / 2) ≤ 0.3650958031 := by
  have check := switchedSpectralNegativeExp_interval (x := (46.43 : ℚ) * 25 / 1152)
    (lower := 0.3650958028) (upper := 0.3650958031)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at check ⊢
  exact check

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem shortExpSecondRightEnd :
    0.1319136628 ≤ exp (-(46.67 : ℝ) * (25 / 288) / 2) ∧
      exp (-(46.67 : ℝ) * (25 / 288) / 2) ≤ 0.1319136631 := by
  have check := switchedSpectralNegativeExp_interval (x := (46.67 : ℚ) * 25 / 576)
    (lower := 0.1319136628) (upper := 0.1319136631)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at check ⊢
  exact check

/-- Exact first spacing price after discarding the left boundary term. -/
theorem switchedSpacingFirstCap :
    1.25506 * (switchedSpacingChordValue 0 (25 / 288) (77 / 288) (46.43 / 2) +
       switchedSpacingChordValue (25 / 288) (25 / 144) (77 / 288) (46.43 / 2)) ≤
     0.238 * (1.0499685558494 : ℝ) := by
  obtain ⟨midLower, midUpper⟩ := shortExpFirstMid
  obtain ⟨endLower, endUpper⟩ := shortExpFirstEnd
  norm_num [switchedSpacingChordValue] at midLower midUpper endLower endUpper ⊢
  linarith

/-- Exact second spacing price after charging the left count at 90%. -/
theorem switchedSpacingSecondCap :
    let tail := exp (-(46.67 : ℝ) * (25 / 288) / 2)
    1.25506 * (switchedSpacingChordValue 0 (25 / 576) (17 / 48) (46.43 / 2) +
       switchedSpacingChordValue (25 / 576) (25 / 288) (17 / 48) (46.43 / 2)) -
      2 * 0.9 * tail * (1 - tail) / ((77 / 288) * 46.67) ≤ 0.456 * (0.2831673914306 : ℝ) := by
  intro tail
  obtain ⟨midLower, midUpper⟩ := shortExpSecondMid
  obtain ⟨endLower, endUpper⟩ := shortExpFirstMid
  obtain ⟨tailLower, tailUpper⟩ := shortExpSecondRightEnd
  have positive : 0 ≤ tail := (exp_pos _).le
  have tailBound : (0.1319136628 : ℝ) * (1 - 0.1319136631) ≤ tail * (1 - tail) :=
    mul_le_mul tailLower (sub_le_sub_left tailUpper _) (by norm_num) positive
  norm_num [switchedSpacingChordValue] at midLower midUpper endLower endUpper tailBound ⊢
  linarith

#print axioms switchedSpacingFirstCap
#print axioms switchedSpacingSecondCap

end UnifiedSievePilot
