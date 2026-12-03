import SprintTailSwitchedMellin
import PilotPoissonWindow
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real ChenSections.Section4Spectrum ChenMiddle.Conversion ChenSections.SectionFourPrincipal

noncomputable section

/-- The original Mellin long hat, now stated in the active proof environment. -/
def sprintTailSwitchedOldLongHat {length : ℝ} (lower : 90 ≤ length) : Window where
  left := (31 / 96) * length
  first := (65 / 192) * length
  last := (1 - 3 / 32 - 31 / 96) * length + 1 / 80
  right := (1 - 3 / 32 - 31 / 96) * length + 1 / 80 + (65 / 192 - 31 / 96) * length
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

/-- The old higher long hat has the same descending ramp. -/
def sprintTailSwitchedOldUpperHat {length : ℝ} (lower : 90 ≤ length) : Window where
  left := ((1 - 3 / 32) * length + 1 / 80) / 2
  first := ((1 - 3 / 32) * length + 1 / 80) / 2 + 1 / 5
  last := (sprintTailSwitchedOldLongHat lower).last
  right := (sprintTailSwitchedOldLongHat lower).right
  positive := by linarith
  lower := by linarith
  plateau := by dsimp [sprintTailSwitchedOldLongHat]; linarith
  upper := (sprintTailSwitchedOldLongHat lower).upper

/-- The original short hat is exactly one on the physical short range. -/
def sprintTailSwitchedOldShortHat {length : ℝ} (lower : 90 ≤ length) : Window where
  left := (3 / 32) * length - 1 / 80
  first := (3 / 32) * length
  last := (1 - 2 * (31 / 96)) * length
  right := (1 - 2 * (31 / 96)) * length + 1
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

theorem sprintTailSwitched_oldShortHat_one {length x : ℝ} (lower : 90 ≤ length)
    (left : (3 / 32) * length ≤ x) (right : x ≤ (1 - 2 * (31 / 96)) * length) :
    (sprintTailSwitchedOldShortHat lower).ramp x = 1 := by
  let short := sprintTailSwitchedOldShortHat lower
  have rise : 1 ≤ (x - short.left) / (short.first - short.left) :=
    (one_le_div (sub_pos.mpr short.lower)).2 (sub_le_sub_right left _)
  have fall : 1 ≤ (short.right - x) / (short.right - short.last) :=
    (one_le_div (sub_pos.mpr short.upper)).2 (sub_le_sub_left right _)
  change short.ramp x = 1
  unfold Window.ramp
  rw [min_eq_left (le_min rise fall), max_eq_right zero_le_one]

/-- Below the descending ramp the old long hat agrees pointwise with the
actual rising long weight used by the new switched score. -/
theorem sprintTailSwitched_oldLongHat_eq {length : ℝ} (lower : 90 ≤ length) (p : ℕ)
    (covered : log (p : ℝ) ≤ (1 - 3 / 32 - 31 / 96) * length + 1 / 80) :
    (sprintTailSwitchedOldLongHat lower).ramp (log (p : ℝ)) = revisedUpperLongWeight length p := by
  let long := sprintTailSwitchedOldLongHat lower
  have fall : 1 ≤ (long.right - log (p : ℝ)) / (long.right - long.last) :=
    (one_le_div (sub_pos.mpr long.upper)).2 (sub_le_sub_left covered _)
  have positive : 0 < length := by linarith only [lower]
  change long.ramp (log (p : ℝ)) = _
  unfold Window.ramp
  rw [← min_assoc, min_eq_left ((min_le_left _ _).trans fall)]
  unfold revisedUpperLongWeight longColumnLowerRamp
  have ratios : (log (p : ℝ) - (31 / 96) * length) /
      ((65 / 192) * length - (31 / 96) * length) =
        (log (p : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96) := by
    have den : (65 / 192 : ℝ) * length - (31 / 96) * length ≠ 0 := by
      exact (sub_pos.mpr (mul_lt_mul_of_pos_right (by norm_num) positive)).ne'
    field_simp [den, positive.ne'] <;> ring
  change max 0 (min 1 ((log (p : ℝ) - (31 / 96) * length) /
      ((65 / 192) * length - (31 / 96) * length))) = _
  rw [ratios, min_max_distrib_left, min_eq_right zero_le_one]

/-- On the exact Mellin profile, the physical pair of long marks agrees
with the two old long hats, even when an individual prime is beyond the plateau. -/
theorem sprintTailSwitched_actualLongPair_eq_oldHats {N q p t : ℕ}
    (positive : 0 < N) (shortPositive : 0 < q) (leftPositive : 0 < p) (rightPositive : 0 < t)
    (lower : 90 ≤ log (N : ℝ)) (shortLower : (3 / 32) * log (N : ℝ) - 1 / 80 ≤ log (q : ℝ))
    (character : ℕ → ℂ) :
    let length := log (N : ℝ)
    let radial : ℂ := (quadraticProfile length 4 ((q : ℝ) * p * t / N) : ℂ)
    (((revisedUpperLongWeight length p : ℝ) : ℂ) * character p) *
        (((revisedUpperLongWeight length t : ℝ) : ℂ) * character t) * radial =
      (((sprintTailSwitchedOldLongHat lower).ramp (log (p : ℝ)) : ℝ) : ℂ) * character p *
          ((((sprintTailSwitchedOldLongHat lower).ramp (log (t : ℝ)) : ℝ) : ℂ) * character t) * radial := by
  intro length radial
  let original (r : ℕ) := ((revisedUpperLongWeight length r : ℝ) : ℂ) * character r
  let hat (r : ℕ) := (((sprintTailSwitchedOldLongHat lower).ramp (log (r : ℝ)) : ℝ) : ℂ) * character r
  change original p * original t * radial = hat p * hat t * radial
  apply sprintSwitched_longPair_eq_hats positive shortPositive leftPositive rightPositive shortLower original hat
  · intro r below
    have covered : log (r : ℝ) ≤ (1 - 3 / 32 - 31 / 96) * log (N : ℝ) + 1 / 80 :=
      below.trans (by linarith only [lower])
    have zero := (sprintTailSwitchedOldLongHat lower).left_zero below
    unfold original hat
    rw [← sprintTailSwitched_oldLongHat_eq lower r covered, zero]
    simp
  · intro r covered
    unfold original hat
    rw [sprintTailSwitched_oldLongHat_eq lower r covered]

private theorem sprintTailSwitched_oldUpper_first_exp {length : ℝ} (lower : 90 ≤ length) :
    exp (sprintTailSwitchedOldUpperHat lower).first ≤
      2 * ((4 / 5) * exp ((1 - 3 / 32) * length / 4)) ^ 2 := by
  have enclosure := ordinaryRationalExp_sound (argument := (33 / 160 : ℚ))
    (scale := 1) (terms := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have upper := enclosure.2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at upper
  have coefficient : exp (33 / 160) ≤ (32 / 25 : ℝ) := by linarith only [upper]
  calc
    _ = exp (33 / 160) * exp ((1 - 3 / 32) * length / 4) ^ 2 := by
      rw [sq, ← exp_add, ← exp_add]
      congr 1
      dsimp [sprintTailSwitchedOldUpperHat]
      ring
    _ ≤ (32 / 25) * exp ((1 - 3 / 32) * length / 4) ^ 2 :=
      mul_le_mul_of_nonneg_right coefficient (sq_nonneg _)
    _ = _ := by ring

/-- The old high-frequency large sieve applies on the full support of
the difference of the two long hats used with the actual switched sum. -/
theorem sprintTailSwitched_longDifference_support {length p : ℝ} (lower : 90 ≤ length)
    (positive : 0 < p)
    (nonzero : (sprintTailSwitchedOldLongHat lower).ramp (log p) -
      (sprintTailSwitchedOldUpperHat lower).ramp (log p) ≠ 0) :
    exp ((31 / 96) * length) < p ∧
      p < 2 * ((4 / 5) * exp ((1 - 3 / 32) * length / 4)) ^ 2 := by
  let long := sprintTailSwitchedOldLongHat lower
  let upper := sprintTailSwitchedOldUpperHat lower
  have beforeUpperLeft : long.left ≤ upper.left := by
    dsimp [long, upper, sprintTailSwitchedOldLongHat, sprintTailSwitchedOldUpperHat]
    linarith only [lower]
  have beforeUpperFirst : long.first ≤ upper.first := by
    dsimp [long, upper, sprintTailSwitchedOldLongHat, sprintTailSwitchedOldUpperHat]
    linarith only [lower]
  have afterLeft : long.left < log p := by
    by_contra! before
    exact nonzero (by rw [long.left_zero before, upper.left_zero (before.trans beforeUpperLeft), sub_zero])
  have beforeFirst : log p < upper.first := by
    by_contra! after
    have longRise : 1 ≤ (log p - long.left) / (long.first - long.left) :=
      (one_le_div (sub_pos.mpr long.lower)).2 (sub_le_sub_right (beforeUpperFirst.trans after) _)
    have upperRise : 1 ≤ (log p - upper.left) / (upper.first - upper.left) :=
      (one_le_div (sub_pos.mpr upper.lower)).2 (sub_le_sub_right after _)
    have same : long.ramp (log p) = upper.ramp (log p) := by
      unfold Window.ramp
      rw [← min_assoc, min_eq_left longRise, ← min_assoc, min_eq_left upperRise] <;> rfl
    exact nonzero (sub_eq_zero.mpr same)
  constructor
  · rw [← exp_log positive]
    exact exp_lt_exp.mpr afterLeft
  · rw [← exp_log positive]
    exact (exp_lt_exp.mpr beforeFirst).trans_le (sprintTailSwitched_oldUpper_first_exp lower)

#print axioms sprintTailSwitched_oldShortHat_one
#print axioms sprintTailSwitched_oldLongHat_eq
#print axioms sprintTailSwitched_actualLongPair_eq_oldHats
#print axioms sprintTailSwitched_longDifference_support

end

end UnifiedSievePilot
