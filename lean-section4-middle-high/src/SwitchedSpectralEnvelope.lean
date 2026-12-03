import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

/-- The product cap for the two square indices persists when each true index
is replaced by the lower end of its band. -/
theorem switchedBandSupport {radius r j u v rMin jMin uMin vMin : ℕ}
    (radialBound : rMin ≤ r) (commonBound : jMin ≤ j)
    (leftBound : uMin ≤ u) (rightBound : vMin ≤ v)
    (leftSupport : r * j * u ≤ radius) (rightSupport : r * j * v ≤ radius) :
    rMin * jMin * uMin ≤ radius ∧ rMin * jMin * vMin ≤ radius := by
  have common := Nat.mul_le_mul radialBound commonBound
  exact ⟨(Nat.mul_le_mul common leftBound).trans leftSupport,
    (Nat.mul_le_mul common rightBound).trans rightSupport⟩

/-- With a positive divisor, the integer recurrence used for the physical
square weights is upward-rounded. -/
theorem switchedCeilDivide_spec (numerator divisor : ℕ) (positive : 0 < divisor) :
    numerator ≤ (numerator + divisor - 1) / divisor * divisor := by
  have quotient := Nat.mod_add_div (numerator + divisor - 1) divisor
  have remainder := Nat.mod_lt (numerator + divisor - 1) positive
  rw [Nat.mul_comm]
  omega

/-- Finite positive bucket weights factor into separately grouped sums.
Use the exact same formula for ordinary mass and spaced mass, supplying the
local spacing factors to the three nonprincipal coordinates. -/
theorem switchedBandMass_factor {α β γ δ : Type*}
    (radial : Finset α) (common : Finset β) (left : Finset γ) (right : Finset δ)
    (radialMass : α → ℝ) (commonMass : β → ℝ) (leftMass : γ → ℝ) (rightMass : δ → ℝ) :
    (∑ r ∈ radial, ∑ j ∈ common, ∑ u ∈ left, ∑ v ∈ right,
      radialMass r * commonMass j * leftMass u * rightMass v) =
    (∑ r ∈ radial, radialMass r) * (∑ j ∈ common, commonMass j) *
      (∑ u ∈ left, leftMass u) * (∑ v ∈ right, rightMass v) := by
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Replacing a supported fourfold sum by the full product of its band totals
enlarges the mass for any nonnegative four local weights. -/
theorem switchedBandMass_le_factor {α β γ δ : Type*}
    (radial : Finset α) (common : Finset β) (left : Finset γ) (right : Finset δ)
    (allowed : α → β → γ → δ → Prop)
    (radialMass : α → ℝ) (commonMass : β → ℝ) (leftMass : γ → ℝ) (rightMass : δ → ℝ)
    (radialNonneg : ∀ r ∈ radial, 0 ≤ radialMass r) (commonNonneg : ∀ j ∈ common, 0 ≤ commonMass j)
    (leftNonneg : ∀ u ∈ left, 0 ≤ leftMass u) (rightNonneg : ∀ v ∈ right, 0 ≤ rightMass v) :
    (∑ r ∈ radial, ∑ j ∈ common, ∑ u ∈ left, ∑ v ∈ right,
      if allowed r j u v then radialMass r * commonMass j * leftMass u * rightMass v else 0) ≤
    (∑ r ∈ radial, radialMass r) * (∑ j ∈ common, commonMass j) *
      (∑ u ∈ left, leftMass u) * (∑ v ∈ right, rightMass v) := by
  rw [← switchedBandMass_factor]
  apply Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun j hj =>
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg (radialNonneg r hr) (commonNonneg j hj))
      (leftNonneg u hu)) (rightNonneg v hv)

#print axioms switchedBandSupport
#print axioms switchedCeilDivide_spec
#print axioms switchedBandMass_le_factor

end UnifiedSievePilot
