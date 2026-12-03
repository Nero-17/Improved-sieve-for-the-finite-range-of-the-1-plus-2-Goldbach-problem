import SprintCentralWheelDivisors

namespace UnifiedSievePilot

open Finset

def centralWheelMomentNumerator (upto : ℕ) : ℕ :=
  upto * centralWheelCount upto - centralWheelIndexSum upto + 2 * centralWheelDivisorsBound upto

def centralWheelGrid : ℕ → ℕ
  | 0 => 200
  | index + 1 =>
    let current := centralWheelGrid index
    min 1000000 (current + if current < 400 then 1 else current / 75)

set_option maxRecDepth 4096 in
theorem centralWheelGrid_last : centralWheelGrid 799 = 1000000 := by decide +kernel

theorem centralWheelGrid_upper (index : ℕ) : centralWheelGrid index ≤ 1000000 := by
  cases index
  · decide
  · unfold centralWheelGrid
    exact Nat.min_le_left _ _

/-- The uncut wheel bound at a right endpoint, divided by the product
of the adjacent endpoints, rounded with integers. -/
def centralWheelGridCellCertified (index : ℕ) : Prop :=
  1000000 * centralWheelMomentNumerator (centralWheelGrid (index + 1)) ≤
    150175 * centralWheelGrid (index + 1) * centralWheelGrid index

instance (index : ℕ) : Decidable (centralWheelGridCellCertified index) := by
  unfold centralWheelGridCellCertified
  infer_instance

end UnifiedSievePilot
