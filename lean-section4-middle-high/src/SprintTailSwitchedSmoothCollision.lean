import SprintTailSwitchedSmoothCore

namespace UnifiedSievePilot

open Finset Real

noncomputable section

private theorem sprintTailSwitched_smoothCollision_le {radius short : ℕ}
    (radiusPositive : 0 < radius) (shortLarge : 3 < short) :
    sprintSwitchedExactCollision radius short ≤ (1 / (1 - 1 / ((short : ℝ) - 2))) ^ 2 := by
  let eligible := switchedEligiblePrimes radius
  let mass := switchedDivisorMass eligible radius
  let den := sprintTailSwitchedDenominator radius short
  have eligibleLarge (p : ℕ) (member : p ∈ eligible) : 2 < p :=
    (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec member).1
  have denPositive : 0 < den := switchedCompensator_denominator_pos eligibleLarge radiusPositive shortLarge
  have massPositive : 0 < mass := switchedDivisorMass_pos eligibleLarge radiusPositive
  have shortReal : (3 : ℝ) < short := by exact_mod_cast shortLarge
  have gapPositive : 0 < (short : ℝ) - 2 := by linarith only [shortReal]
  have fractionPositive : 0 < 1 - 1 / ((short : ℝ) - 2) :=
    sub_pos.mpr ((div_lt_one gapPositive).2 (by linarith only [shortReal]))
  have reduced := switchedDivisorMass_mono eligibleLarge (Nat.div_le_self radius short)
  have lower : mass * (1 - 1 / ((short : ℝ) - 2)) ≤ den := by
    rw [show mass * (1 - 1 / ((short : ℝ) - 2)) = mass - mass / ((short : ℝ) - 2) by ring]
    exact sub_le_sub_left (div_le_div_of_nonneg_right reduced gapPositive.le) _
  change mass ^ 2 / den ^ 2 ≤ _
  rw [← div_pow]
  apply pow_le_pow_left₀ (div_nonneg massPositive.le denPositive.le) _ 2
  exact (div_le_div_iff₀ denPositive fractionPositive).2 (by simpa only [one_mul] using lower)

/-- The uniform collision charge at the actual radius throughout the tail. -/
theorem sprintTailSwitched_tail_core_le_smooth {N : ℕ} (lower : 280 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    switchedCoreScore N radius ≤ (1 + 1 / 10000000 : ℝ) *
      sprintTailSwitchedSmoothCore ((by norm_num : (90 : ℝ) ≤ 280).trans lower) radius := by
  intro length radius
  have longEnough : 42 ≤ log (N : ℝ) := (by norm_num : (42 : ℝ) ≤ 280).trans lower
  obtain ⟨cutoffLower, cutoffLeRadius⟩ := sprintSwitched_geometry longEnough
  have radiusPositive : 0 < radius := (by decide : 0 < 7).trans_le
    ((Nat.le_floor_iff (switchedRadius_pos _).le).mpr
      (by exact_mod_cast cutoffLower.le.trans cutoffLeRadius))
  have massPositive : 0 < switchedDivisorMass (switchedEligiblePrimes radius) radius :=
    switchedDivisorMass_pos (fun _ member => (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec member).1) radiusPositive
  have expLower : (2 : ℝ) ^ (26 : ℕ) ≤ exp ((3 / 32) * length) := by
    calc
      _ ≤ (exp 1) ^ (26 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
      _ = exp 26 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by dsimp [length]; linarith only [lower])
  have shortLower (triple : ℕ × ℕ × ℕ) (member : triple ∈ switchedAmbientTriples N) :
      (2 : ℝ) ^ (26 : ℕ) ≤ (triple.1 : ℝ) :=
    expLower.trans (mem_filter.mp member).2.2.1.le
  refine sprintTailSwitched_core_le_smooth ((by norm_num : (90 : ℝ) ≤ 280).trans lower)
    (by norm_num) ?_ massPositive.ne' ?_
  · intro triple member
    have shortLarge : 3 < triple.1 := by
      exact_mod_cast (show (3 : ℝ) < (triple.1 : ℝ) from (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (26 : ℕ)).trans_le
        (shortLower triple member))
    exact (switchedCompensator_denominator_pos (fun _ included => (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec included).1) radiusPositive shortLarge).ne'
  · intro triple member
    have above := shortLower triple member
    have shortLarge : 3 < triple.1 := by
      exact_mod_cast (show (3 : ℝ) < (triple.1 : ℝ) from (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (26 : ℕ)).trans_le above)
    have denGe : (2 : ℝ) ^ (26 : ℕ) - 2 ≤ (triple.1 : ℝ) - 2 := sub_le_sub_right above _
    have denPos : 0 < (2 : ℝ) ^ (26 : ℕ) - 2 := by norm_num
    have baseGe : 1 - 1 / ((2 : ℝ) ^ (26 : ℕ) - 2) ≤ 1 - 1 / ((triple.1 : ℝ) - 2) :=
      sub_le_sub_left (one_div_le_one_div_of_le denPos denGe) _
    calc
      _ ≤ (1 / (1 - 1 / ((triple.1 : ℝ) - 2))) ^ 2 := sprintTailSwitched_smoothCollision_le radiusPositive shortLarge
      _ ≤ (1 / (1 - 1 / ((2 : ℝ) ^ (26 : ℕ) - 2))) ^ 2 :=
        pow_le_pow_left₀ (one_div_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 - 1 / ((2 : ℝ) ^ (26 : ℕ) - 2)).trans baseGe))
          (one_div_le_one_div_of_le (by norm_num) baseGe) 2
      _ ≤ _ := by norm_num

#print axioms sprintTailSwitched_tail_core_le_smooth

end

end UnifiedSievePilot
