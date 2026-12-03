import SwitchedMass
import SieveScore

namespace UnifiedSievePilot

open Real
open scoped Classical

noncomputable section

def pilotSwitchedCollisionCap : ℝ := (1 - 1 / (77 * (2.14905 : ℝ)))⁻¹ ^ 2

def switchedCollisionFactor (radius q : ℕ) : ℝ :=
  let total := switchedDivisorMass (switchedEligiblePrimes radius) radius
  if q ≤ radius then (1 - 1 / (((q : ℝ) - 2) * total))⁻¹ ^ 2 else 1

set_option maxHeartbeats 500000 in
theorem pilotSwitched_collision_control {length : ℝ} {q : ℕ}
    (left : 46.43 ≤ length) (right : length ≤ 46.67)
    (prime : q.Prime) (above : exp ((3 / 32 : ℝ) * length) < (q : ℝ)) :
    let radius := ⌊switchedRadius length⌋₊
    let total := switchedDivisorMass (switchedEligiblePrimes radius) radius
    let denominator := total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / q) / ((q : ℝ) - 2)
    0 < denominator ∧
      (denominator⁻¹) ^ 2 = (total⁻¹) ^ 2 * switchedCollisionFactor radius q ∧
      0 ≤ switchedCollisionFactor radius q ∧ switchedCollisionFactor radius q ≤ pilotSwitchedCollisionCap := by
  intro radius total denominator
  obtain ⟨radiusLower, _, cutoffLower, _⟩ := switched_pilot_geometry left right
  have aboveCutoff : exp (3 * length / 32) < (q : ℝ) := by
    convert above using 2 <;> ring
  have qAbove : 77 < q := by exact_mod_cast cutoffLower.trans aboveCutoff
  have qLarge : 79 ≤ q := by
    have notComposite : q ≠ 78 := fun equality => (by decide : ¬Nat.Prime 78) (equality ▸ prime)
    omega
  have qLower : (79 : ℝ) ≤ q := by exact_mod_cast qLarge
  have qFactor : 77 ≤ (q : ℝ) - 2 := by linarith
  have qPositive : 0 < (q : ℝ) - 2 := by linarith
  have radiusIntegerLower : 689 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos length).le).mpr radiusLower.le
  have totalLower : 2.14905 < total := switchedPilot_divisorMass_lower radiusIntegerLower
  have totalPositive : 0 < total := by linarith
  have productLower : (77 * 2.14905 : ℝ) ≤ ((q : ℝ) - 2) * total :=
    mul_le_mul qFactor totalLower.le (by norm_num) qPositive.le
  have capBasePositive : 0 < 1 - 1 / (77 * (2.14905 : ℝ)) := by norm_num
  have baseOrder : 1 - 1 / (77 * (2.14905 : ℝ)) ≤ 1 - 1 / (((q : ℝ) - 2) * total) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by norm_num) productLower) _
  have basePositive := capBasePositive.trans_le baseOrder
  have restricted := switchedPilot_restrictedMass left right aboveCutoff
  by_cases collides : q ≤ radius
  · have den : denominator = total * (1 - 1 / (((q : ℝ) - 2) * total)) := by
      change total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / q) / ((q : ℝ) - 2) = _
      rw [restricted, ite_eq_left collides]
      field_simp [qPositive.ne', totalPositive.ne']
    have factor : switchedCollisionFactor radius q = (1 - 1 / (((q : ℝ) - 2) * total))⁻¹ ^ 2 := by
      unfold switchedCollisionFactor
      exact ite_eq_left collides
    refine ⟨by rw [den]; exact mul_pos totalPositive basePositive, ?_, ?_, ?_⟩
    · rw [den, factor, mul_inv, mul_pow]
    · rw [factor]
      exact sq_nonneg _
    · have inverseOrder := (inv_le_inv₀ basePositive capBasePositive).mpr baseOrder
      rw [factor]
      change (1 - 1 / (((q : ℝ) - 2) * total))⁻¹ ^ 2 ≤ (1 - 1 / (77 * (2.14905 : ℝ)))⁻¹ ^ 2
      exact pow_le_pow_left₀ (inv_nonneg.mpr basePositive.le) inverseOrder 2
  · have den : denominator = total := by
      change total - switchedDivisorMass (switchedEligiblePrimes radius) (radius / q) / ((q : ℝ) - 2) = _
      rw [restricted, ite_eq_right collides, zero_div, sub_zero]
    have factor : switchedCollisionFactor radius q = 1 := by
      unfold switchedCollisionFactor
      exact ite_eq_right collides
    refine ⟨by simpa only [den] using totalPositive, ?_, ?_, ?_⟩
    · rw [den, factor, mul_one]
    · rw [factor]
      exact zero_le_one
    · rw [factor]
      norm_num [pilotSwitchedCollisionCap]

theorem pilotSwitched_collision_free_upperBand {length : ℝ} {q : ℕ}
    (positive : 0 < length) (above : exp ((77 / 288 : ℝ) * length) ≤ (q : ℝ)) :
    switchedCollisionFactor ⌊switchedRadius length⌋₊ q = 1 := by
  have radiusBelow : switchedRadius length < exp ((77 / 288 : ℝ) * length) := by
    unfold switchedRadius
    have ratio : (1 + exp ((length - 75) / 3)) / (49 / 30 + exp ((length - 75) / 3)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    exact (mul_lt_of_lt_one_right (exp_pos _) ratio).trans
      (exp_lt_exp.mpr (by linarith))
  have floorBelow : ((⌊switchedRadius length⌋₊ : ℕ) : ℝ) < q :=
    (Nat.floor_le (switchedRadius_pos _).le).trans_lt (radiusBelow.trans_le above)
  have below : ⌊switchedRadius length⌋₊ < q := by exact_mod_cast floorBelow
  simp [switchedCollisionFactor, not_le_of_gt below]

#print axioms pilotSwitched_collision_control
#print axioms pilotSwitched_collision_free_upperBand

end

end UnifiedSievePilot
