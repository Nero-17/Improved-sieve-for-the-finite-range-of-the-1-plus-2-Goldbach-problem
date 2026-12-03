import ChenSections.MiddleRevisedCentralPhysicalWindows
import ChenSections.MiddleRevisedPoissonEnvelopeIntegrals

namespace ChenSections.MiddleRevised

open Real Section4Spectrum

noncomputable section

/-- Frozen mass of the long window, with its upper ramp denominator rounded down. -/
def commonFrequencyFrozenLongArea (anchor : ℝ) : ℝ :=
  log (((7 / 12) * anchor + 1 / 80) / ((65 / 192) * anchor)) +
    (1 / 64) / (2 * (31 / 96)) + (1 / 64) / (2 * (7 / 12))

def commonFrequencyFrozenLongLinear (anchor : ℝ) : ℝ := 2 / ((65 / 192) * anchor)

def commonFrequencyFrozenLongQuadratic (anchor : ℝ) : ℝ :=
  2 / ((anchor / 64) * ((31 / 96) * anchor)) + 2 / (((65 / 192) * anchor) ^ 2) +
    2 / ((anchor / 64) * ((7 / 12) * anchor))

def commonFrequencyFrozenLongEnvelope (anchor : ℝ) : ℝ → ℝ :=
  poissonThreeBranchEnvelope (commonFrequencyFrozenLongArea anchor)
    (commonFrequencyFrozenLongLinear anchor) (commonFrequencyFrozenLongQuadratic anchor)

theorem commonFrequency_frozenLong_parameters {anchor : ℝ} (anchorLower : 90 ≤ anchor) :
    0 < commonFrequencyFrozenLongArea anchor ∧
      0 < commonFrequencyFrozenLongLinear anchor ∧ 0 < commonFrequencyFrozenLongQuadratic anchor := by
  have positive : 0 < anchor := by linarith
  unfold commonFrequencyFrozenLongArea commonFrequencyFrozenLongLinear commonFrequencyFrozenLongQuadratic
  have ratio : 1 ≤ ((7 / 12) * anchor + 1 / 80) / ((65 / 192) * anchor) :=
    (one_le_div (by positivity)).mpr (by linarith)
  exact ⟨by linarith [log_nonneg ratio], by positivity, by positivity⟩

/-- The actual long-window mass and decay coefficients are bounded at the
frozen length with the denominator rounding from the paper. -/
theorem commonFrequency_longCaps_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (lengthOrdered : anchor ≤ length) :
    let window := centralHWindow length (anchorLower.trans lengthOrdered)
    longWindowAreaCap window ≤ commonFrequencyFrozenLongArea anchor ∧
      2 / window.first ≤ commonFrequencyFrozenLongLinear anchor ∧
      longWindowSecondDecayCap window ≤ commonFrequencyFrozenLongQuadratic anchor := by
  let window := centralHWindow length (anchorLower.trans lengthOrdered)
  have anchorPositive : 0 < anchor := by linarith
  have lengthPositive : 0 < length := anchorPositive.trans_le lengthOrdered
  have longWidth : window.first - window.left = length / 64 := by
    unfold window centralHWindow
    ring
  have longUpperWidth : window.right - window.last = length / 64 := by
    unfold window centralHWindow
    ring
  have plateauRatio (x : ℝ) (positive : 0 < x) :
      ((7 / 12) * x + 1 / 80) / ((65 / 192) * x) =
        (7 / 12) / (65 / 192) + (1 / 80) / ((65 / 192) * x) := by
    field_simp [positive.ne']
  have plateau : log (window.last / window.first) ≤
      log (((7 / 12) * anchor + 1 / 80) / ((65 / 192) * anchor)) := by
    have ratioPositive : 0 < window.last / window.first := by
      unfold window centralHWindow
      positivity
    apply log_le_log ratioPositive
    change ((7 / 12) * length + 1 / 80) / ((65 / 192) * length) ≤ _
    rw [plateauRatio length lengthPositive, plateauRatio anchor anchorPositive]
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) _
  have rising : (window.first - window.left) / (2 * window.left) = (1 / 64) / (2 * (31 / 96)) := by
    rw [longWidth]
    change (length / 64) / (2 * ((31 / 96) * length)) = _
    field_simp [lengthPositive.ne']
  have falling : (window.right - window.last) / (2 * window.last) ≤ (1 / 64) / (2 * (7 / 12)) := by
    rw [longUpperWidth]
    change (length / 64) / (2 * ((7 / 12) * length + 1 / 80)) ≤ _
    calc
      _ ≤ (length / 64) / (2 * ((7 / 12) * length)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp [lengthPositive.ne']
  refine ⟨?_, ?_, ?_⟩
  · unfold longWindowAreaCap commonFrequencyFrozenLongArea
    linarith only [plateau, rising, falling]
  · unfold commonFrequencyFrozenLongLinear centralHWindow
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · unfold longWindowSecondDecayCap commonFrequencyFrozenLongQuadratic
    rw [longWidth, longUpperWidth]
    change 2 / ((length / 64) * ((31 / 96) * length)) + 2 / (((65 / 192) * length) ^ 2) +
      2 / ((length / 64) * ((7 / 12) * length + 1 / 80)) ≤ _
    refine add_le_add (add_le_add ?_ ?_) ?_
    · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul (by linarith only [lengthOrdered]) (by linarith only [lengthOrdered])
        (by positivity) (by positivity)
    · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [lengthOrdered]) _
    · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul (by linarith only [lengthOrdered]) (by linarith only [lengthOrdered])
        (by positivity) (by positivity)

theorem commonFrequency_longEnvelope_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (lengthOrdered : anchor ≤ length) (height : ℝ) :
    longWindowTransformEnvelope (commonFrequencyLongWindow (anchorLower.trans lengthOrdered)) height ≤
      commonFrequencyFrozenLongEnvelope anchor height := by
  rw [commonFrequencyLongWindow_eq_centralH, commonFrequencyFrozenLongEnvelope, poissonThreeBranchEnvelope_eq]
  obtain ⟨area, linear, quadratic⟩ := commonFrequency_longCaps_le_frozen anchorLower lengthOrdered
  by_cases zero : height = 0
  · simpa only [longWindowTransformEnvelope, ite_eq_left zero] using area
  · simp only [longWindowTransformEnvelope, ite_eq_right zero]
    exact min_le_min area (min_le_min (div_le_div_of_nonneg_right linear (abs_nonneg _))
      (div_le_div_of_nonneg_right quadratic (sq_nonneg _)))

/-- The short hat has the same ramp widths at every length, and its plateau
ratio is constant. -/
theorem commonFrequency_shortEnvelope_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (lengthOrdered : anchor ≤ length) (height : ℝ) :
    longWindowTransformEnvelope (commonFrequencyShortWindow (anchorLower.trans lengthOrdered)) height ≤
      longWindowTransformEnvelope (centralMWindow anchor anchorLower) height := by
  have anchorPositive : 0 < anchor := by linarith
  have lengthPositive : 0 < length := anchorPositive.trans_le lengthOrdered
  rw [commonFrequencyShortWindow_eq_centralM]
  apply longWindowTransformEnvelope_le_frozen
  · dsimp [centralMWindow]; linarith only [lengthOrdered]
  · dsimp [centralMWindow]; linarith only [lengthOrdered]
  · dsimp [centralMWindow]; ring
  · dsimp [centralMWindow]; ring
  · have ratio (x : ℝ) (positive : 0 < x) : (17 / 48) * x / ((3 / 32) * x) = 34 / 9 := by
      field_simp [positive.ne']
      ring
    dsimp [centralMWindow]
    rw [ratio _ lengthPositive, ratio _ anchorPositive]

#print axioms commonFrequency_longEnvelope_le_frozen
#print axioms commonFrequency_shortEnvelope_le_frozen

end

end ChenSections.MiddleRevised
