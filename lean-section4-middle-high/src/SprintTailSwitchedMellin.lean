import SwitchedMellinProfile

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.SectionFourPrincipal

/-- The polynomial Mellin kernel vanishes on and above the product cutoff. -/
theorem sprintSwitched_profile_zero_of_logSum {N q p t : ℕ}
    (positive : 0 < N) (shortPositive : 0 < q) (leftPositive : 0 < p) (rightPositive : 0 < t)
    (above : log (N : ℝ) ≤ log (q : ℝ) + log (p : ℝ) + log (t : ℝ)) :
    quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) = 0 := by
  have NPos : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have qPos : (0 : ℝ) < q := Nat.cast_pos.mpr shortPositive
  have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr leftPositive
  have tPos : (0 : ℝ) < t := Nat.cast_pos.mpr rightPositive
  have productPos := mul_pos (mul_pos qPos pPos) tPos
  have productGe : (N : ℝ) ≤ (q : ℝ) * p * t := (Real.log_le_log_iff NPos productPos).mp (by
    rw [Real.log_mul (mul_pos qPos pPos).ne' tPos.ne', Real.log_mul qPos.ne' pPos.ne']
    exact above)
  rcases eq_or_lt_of_le ((one_le_div NPos).2 productGe) with atOne | aboveOne
  · rw [← atOne]
    norm_num [quadraticProfile, quadraticWeight]
  · simp [quadraticProfile, not_le_of_gt aboveOne]

/-- Replace the actual long columns by hats with the same values through
their plateaus. Contributions beyond either plateau vanish identically. -/
theorem sprintSwitched_longPair_eq_hats {N q p t : ℕ} (positive : 0 < N)
    (shortPositive : 0 < q) (leftPositive : 0 < p) (rightPositive : 0 < t)
    (shortLower : (3 / 32) * log (N : ℝ) - 1 / 80 ≤ log (q : ℝ))
    (original hat : ℕ → ℂ)
    (below : ∀ r : ℕ, log (r : ℝ) ≤ (31 / 96) * log (N : ℝ) → original r = 0 ∧ hat r = 0)
    (inside : ∀ r : ℕ, log (r : ℝ) ≤ (1 - 3 / 32 - 31 / 96) * log (N : ℝ) + 1 / 80 → original r = hat r) :
    let radial : ℂ := (quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℂ)
    original p * original t * radial = hat p * hat t * radial := by
  intro radial
  by_cases leftBelow : log (p : ℝ) ≤ (31 / 96) * log (N : ℝ)
  · simp [(below p leftBelow).1, (below p leftBelow).2]
  by_cases rightBelow : log (t : ℝ) ≤ (31 / 96) * log (N : ℝ)
  · simp [(below t rightBelow).1, (below t rightBelow).2]
  by_cases leftInside : log (p : ℝ) ≤ (1 - 3 / 32 - 31 / 96) * log (N : ℝ) + 1 / 80
  · by_cases rightInside : log (t : ℝ) ≤ (1 - 3 / 32 - 31 / 96) * log (N : ℝ) + 1 / 80
    · rw [inside p leftInside, inside t rightInside]
    · have radialZero := sprintSwitched_profile_zero_of_logSum positive shortPositive leftPositive rightPositive
        (by linarith only [shortLower, lt_of_not_ge leftBelow, lt_of_not_ge rightInside])
      simp [radial, radialZero]
  · have radialZero := sprintSwitched_profile_zero_of_logSum positive shortPositive leftPositive rightPositive
      (by linarith only [shortLower, lt_of_not_ge rightBelow, lt_of_not_ge leftInside])
    simp [radial, radialZero]

/-- The exact two identical long columns may be replaced by the difference
and sum of the two old hats. This holds for every actual short weight. -/
theorem sprintSwitched_highColumn_factor {N : ℕ} (positive : 0 < N)
    (shortPoints longPoints : Finset ℕ) (short long upper : ℕ → ℂ)
    (shortPositive : ∀ q ∈ shortPoints, 0 < q) (longPositive : ∀ p ∈ longPoints, 0 < p)
    (shortLower : ∀ q ∈ shortPoints, (3 / 32) * log (N : ℝ) - 1 / 80 ≤ log (q : ℝ))
    (upperZero : ∀ p ∈ longPoints, log (p : ℝ) ≤ ((1 - 3 / 32) * log (N : ℝ) + 1 / 80) / 2 →
      upper p = 0) :
    let radial (q p t : ℕ) : ℂ := (quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℂ)
    (∑ q ∈ shortPoints, ∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * long p * long t * radial q p t) =
      ∑ q ∈ shortPoints, ∑ p ∈ longPoints, ∑ t ∈ longPoints,
        short q * (long p - upper p) * (long t + upper t) * radial q p t := by
  intro radial
  apply sum_congr rfl
  intro q inShort
  have symmetric (p t : ℕ) : radial q p t = radial q t p := by
    dsimp [radial]
    rw [show (q : ℝ) * p * t = q * t * p by ring]
  have mixed : (∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * long p * upper t * radial q p t) =
      ∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * upper p * long t * radial q p t := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro t _
    rw [symmetric t p]
    ring
  have zeros : ∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * upper p * upper t * radial q p t = 0 := by
    apply Finset.sum_eq_zero
    intro p inLeft
    apply Finset.sum_eq_zero
    intro t inRight
    by_cases leftEarly : log (p : ℝ) ≤ ((1 - 3 / 32) * log (N : ℝ) + 1 / 80) / 2
    · simp [upperZero p inLeft leftEarly]
    by_cases rightEarly : log (t : ℝ) ≤ ((1 - 3 / 32) * log (N : ℝ) + 1 / 80) / 2
    · simp [upperZero t inRight rightEarly]
    have radialZero := sprintSwitched_profile_zero_of_logSum positive (shortPositive q inShort)
      (longPositive p inLeft) (longPositive t inRight)
      (by linarith only [shortLower q inShort, lt_of_not_ge leftEarly, lt_of_not_ge rightEarly])
    simp [radial, radialZero]
  symm
  calc
    _ = (∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * long p * long t * radial q p t) +
        (∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * long p * upper t * radial q p t) -
        (∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * upper p * long t * radial q p t) -
        (∑ p ∈ longPoints, ∑ t ∈ longPoints, short q * upper p * upper t * radial q p t) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [mixed, zeros]; ring

#print axioms sprintSwitched_longPair_eq_hats
#print axioms sprintSwitched_highColumn_factor

end UnifiedSievePilot
