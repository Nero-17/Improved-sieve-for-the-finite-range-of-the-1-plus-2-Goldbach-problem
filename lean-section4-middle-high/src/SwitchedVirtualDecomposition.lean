import SwitchedVirtual

namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

noncomputable section

theorem switchedVirtualAverage_add (primes : List ℕ) (first second : Finset ℕ → ℝ)
    (hits : Finset ℕ) :
    switchedVirtualAverage primes (fun state => first state + second state) hits =
      switchedVirtualAverage primes first hits + switchedVirtualAverage primes second hits := by
  induction primes generalizing hits with
  | nil => rfl
  | cons p rest ih =>
      simp only [switchedVirtualAverage, ih]
      ring

theorem switchedVirtualAverage_mul_constant (primes : List ℕ) (value : Finset ℕ → ℝ)
    (constant : ℝ) (hits : Finset ℕ) :
    switchedVirtualAverage primes (fun state => constant * value state) hits =
      constant * switchedVirtualAverage primes value hits := by
  induction primes generalizing hits with
  | nil => rfl
  | cons p rest ih =>
      simp only [switchedVirtualAverage, ih]
      ring

/-- The centered coordinate's mean is zero. Its variance equals p-2, so
the weighted entering branch contributes one copy of 1/(p-2). -/
theorem switchedVirtual_coordinate_square {p : ℕ} (large : 2 < p) (without entering : ℝ) :
    switchedVirtualSurvival p * (without + entering / ((p : ℝ) - 2)) ^ 2 +
      (1 - switchedVirtualSurvival p) *
        (without + (2 - (p : ℝ)) * (entering / ((p : ℝ) - 2))) ^ 2 =
    without ^ 2 + entering ^ 2 / ((p : ℝ) - 2) := by
  have realLarge : (2 : ℝ) < p := by exact_mod_cast large
  have minusOne : (p : ℝ) - 1 ≠ 0 := by linarith
  have minusTwo : (p : ℝ) - 2 ≠ 0 := by linarith
  unfold switchedVirtualSurvival
  field_simp [minusOne, minusTwo] <;> ring

#print axioms switchedVirtual_coordinate_square

end
end UnifiedSievePilot
