import SwitchedPhysicalAmplitude
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace UnifiedSievePilot

open Real Finset
open scoped Classical BigOperators

noncomputable section

def pilotCollisionPrimes : Finset ℕ := (Icc 79 730).filter Nat.Prime

private def pilotCollisionTerm (q : ℕ) : ℚ :=
  (((1 : ℚ) - 1 / (((q : ℚ) - 2) * 2.14905))⁻¹ ^ 2 - 1) / q

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem pilotCollisionRational : ∑ q ∈ pilotCollisionPrimes, pilotCollisionTerm q ≤ 0.002066885 := by
  decide +kernel

private theorem pilotCollisionTerm_cast (q : ℕ) :
    (pilotCollisionTerm q : ℝ) =
      (((1 : ℝ) - 1 / (((q : ℝ) - 2) * 2.14905))⁻¹ ^ 2 - 1) / q := by
  unfold pilotCollisionTerm
  push_cast
  norm_num

/-- Only the short prime can collide. The true radius and the true Selberg
mass give a termwise bound by the fixed 79–730 certificate. -/
theorem switchedPilot_collisionMass_le {length : ℝ} (left : 46.43 ≤ length)
    (right : length ≤ 46.67) (shorts : Finset ℕ)
    (prime : ∀ q ∈ shorts, q.Prime)
    (above : ∀ q ∈ shorts, exp ((3 / 32 : ℝ) * length) < (q : ℝ)) :
    (∑ q ∈ shorts, (switchedCollisionFactor ⌊switchedRadius length⌋₊ q - 1) / (q : ℝ)) ≤
      0.002066885 := by
  let radius := ⌊switchedRadius length⌋₊
  let total := switchedDivisorMass (switchedEligiblePrimes radius) radius
  obtain ⟨radiusLower, radiusUpper, cutoffLower, _⟩ := switched_pilot_geometry left right
  have radiusLowerNat : 689 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos length).le).mpr radiusLower.le
  have radiusUpperNat : radius ≤ 730 :=
    Nat.le_of_lt_succ (show radius < 731 from (Nat.floor_lt (switchedRadius_pos length).le).mpr radiusUpper)
  have totalLower : 2.14905 ≤ total := (switchedPilot_divisorMass_lower radiusLowerNat).le
  let colliding := shorts.filter (fun q => q ≤ radius)
  have subset : colliding ⊆ pilotCollisionPrimes := by
    intro q member
    obtain ⟨inShorts, below⟩ := mem_filter.mp member
    have aboveCut : exp (3 * length / 32) < (q : ℝ) := by
      convert above q inShorts using 2 <;> ring
    have gt : 77 < q := by exact_mod_cast cutoffLower.trans aboveCut
    have ne : q ≠ 78 := fun equality => (by decide : ¬Nat.Prime 78) (equality ▸ prime q inShorts)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, below.trans radiusUpperNat⟩, prime q inShorts⟩
  have basePositive {q : ℕ} (large : 79 ≤ q) :
      0 < (1 : ℝ) - 1 / (((q : ℝ) - 2) * 2.14905) := by
    have qLarge : (79 : ℝ) ≤ q := by exact_mod_cast large
    have den : 1 < ((q : ℝ) - 2) * 2.14905 := by linarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr den)
  have termNonnegative (q : ℕ) (member : q ∈ pilotCollisionPrimes) :
      0 ≤ (pilotCollisionTerm q : ℝ) := by
    rw [pilotCollisionTerm_cast]
    have large := (mem_Icc.mp (mem_filter.mp member).1).1
    have qLarge : (79 : ℝ) ≤ q := by exact_mod_cast large
    have baseLe : (1 : ℝ) - 1 / (((q : ℝ) - 2) * 2.14905) ≤ 1 := by
      exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
    have invLe := (inv_le_inv₀ zero_lt_one (basePositive large)).mpr baseLe
    rw [inv_one] at invLe
    exact div_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ zero_le_one invLe 2))
      (Nat.cast_nonneg _)
  change (∑ q ∈ shorts, (switchedCollisionFactor radius q - 1) / (q : ℝ)) ≤ _
  calc
    _ = ∑ q ∈ colliding, (switchedCollisionFactor radius q - 1) / (q : ℝ) := by
      rw [show colliding = shorts.filter (fun q => q ≤ radius) from rfl, sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases h : q ≤ radius <;> simp [switchedCollisionFactor, h]
    _ ≤ ∑ q ∈ colliding, (pilotCollisionTerm q : ℝ) := by
      apply sum_le_sum
      intro q member
      have large := (mem_Icc.mp (mem_filter.mp (subset member)).1).1
      have qLarge : (79 : ℝ) ≤ q := by exact_mod_cast large
      have denOrder : ((q : ℝ) - 2) * 2.14905 ≤ ((q : ℝ) - 2) * total :=
        mul_le_mul_of_nonneg_left totalLower (by linarith)
      have oldDenPositive : 0 < ((q : ℝ) - 2) * 2.14905 := by linarith
      have baseOrder :
          (1 : ℝ) - 1 / (((q : ℝ) - 2) * 2.14905) ≤
            1 - 1 / (((q : ℝ) - 2) * total) :=
        sub_le_sub_left (one_div_le_one_div_of_le oldDenPositive denOrder) 1
      have actualBasePositive := (basePositive large).trans_le baseOrder
      have invLe := (inv_le_inv₀ actualBasePositive (basePositive large)).mpr baseOrder
      have invNonnegative : 0 ≤ (1 - 1 / (((q : ℝ) - 2) * total))⁻¹ :=
        inv_nonneg.mpr actualBasePositive.le
      rw [pilotCollisionTerm_cast]
      unfold switchedCollisionFactor
      rw [if_pos (mem_filter.mp member).2]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (pow_le_pow_left₀ invNonnegative invLe 2) 1) (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ pilotCollisionPrimes, (pilotCollisionTerm q : ℝ) :=
      sum_le_sum_of_subset_of_nonneg subset (fun q member _ => termNonnegative q member)
    _ ≤ _ := by
      have checked := (Rat.cast_le (K := ℝ)).mpr pilotCollisionRational
      push_cast at checked
      norm_num at checked ⊢
      exact checked

#print axioms switchedPilot_collisionMass_le

end

end UnifiedSievePilot
