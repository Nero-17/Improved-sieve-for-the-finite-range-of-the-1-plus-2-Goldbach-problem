import SwitchedMajorant

/-! Finite independent missing-prime coordinates in the switched square. -/
namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

noncomputable section

def switchedVirtualSurvival (p : ℕ) : ℝ :=
  1 - 1 / ((p : ℝ) - 1)

/-- Independent Bernoulli averaging. The update records a hit at the current
prime; call the average with the empty hit set for the physical square. -/
def switchedVirtualAverage :
    List ℕ → (Finset ℕ → ℝ) → Finset ℕ → ℝ
  | [], value, hits => value hits
  | p :: rest, value, hits =>
      switchedVirtualSurvival p * switchedVirtualAverage rest value hits +
      (1 - switchedVirtualSurvival p) * switchedVirtualAverage rest value (insert p hits)

private theorem switchedVirtualSurvival_bounds {p : ℕ} (large : 2 < p) :
    0 < switchedVirtualSurvival p ∧ switchedVirtualSurvival p ≤ 1 := by
  have lower : (2 : ℝ) < p := by exact_mod_cast large
  have denominator : 0 < (p : ℝ) - 1 := by linarith
  unfold switchedVirtualSurvival
  exact ⟨sub_pos.mpr ((div_lt_one denominator).mpr (by linarith)),
    sub_le_self _ (by positivity)⟩

theorem switchedVirtualAverage_nonneg (primes : List ℕ) (value : Finset ℕ → ℝ)
    (large : ∀ p ∈ primes, 2 < p) (valueNonnegative : ∀ hits, 0 ≤ value hits) (hits : Finset ℕ) :
    0 ≤ switchedVirtualAverage primes value hits := by
  induction primes generalizing hits with
  | nil => exact valueNonnegative hits
  | cons p rest ih =>
      have head := switchedVirtualSurvival_bounds (large p (by simp))
      have tail : ∀ q ∈ rest, 2 < q := fun q member => large q (List.mem_cons_of_mem _ member)
      exact add_nonneg (mul_nonneg head.1.le (ih tail hits))
        (mul_nonneg (sub_nonneg.mpr head.2) (ih tail (insert p hits)))

def switchedVirtualSurvivalProduct (primes : List ℕ) : ℝ :=
  (primes.map switchedVirtualSurvival).prod

theorem switchedVirtualSurvivalProduct_pos (primes : List ℕ)
    (large : ∀ p ∈ primes, 2 < p) : 0 < switchedVirtualSurvivalProduct primes := by
  unfold switchedVirtualSurvivalProduct
  induction primes with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_pos (switchedVirtualSurvival_bounds (large p (by simp))).1
        (ih fun q member => large q (List.mem_cons_of_mem _ member))

/-- The one path with no extra hits provides a lower bound for any
nonnegative integrand. The other paths all have nonnegative contribution. -/
theorem switchedVirtualAverage_ge_no_hits (primes : List ℕ) (value : Finset ℕ → ℝ)
    (large : ∀ p ∈ primes, 2 < p) (valueNonnegative : ∀ hits, 0 ≤ value hits) (hits : Finset ℕ) :
    switchedVirtualSurvivalProduct primes * value hits ≤ switchedVirtualAverage primes value hits := by
  induction primes generalizing hits with
  | nil => simp [switchedVirtualSurvivalProduct, switchedVirtualAverage]
  | cons p rest ih =>
      have head := switchedVirtualSurvival_bounds (large p (by simp))
      have tail : ∀ q ∈ rest, 2 < q := fun q member => large q (List.mem_cons_of_mem _ member)
      have upper := mul_le_mul_of_nonneg_left (ih tail hits) head.1.le
      have remainder := mul_nonneg (sub_nonneg.mpr head.2)
        (switchedVirtualAverage_nonneg rest value tail valueNonnegative (insert p hits))
      simp only [switchedVirtualSurvivalProduct, List.map_cons, List.prod_cons, mul_assoc] at upper ⊢
      exact upper.trans (le_add_of_nonneg_right remainder)

/-- Dividing the virtual-square average by the probability of no hit
preserves any lower majorant already proved on the physical coefficients. -/
theorem switchedVirtualSquare_normalized_ge_one
    (primes : List ℕ) (large : ∀ p ∈ primes, 2 < p)
    (squareRoot : Finset ℕ → ℝ) (physical : 1 ≤ squareRoot ∅ ^ 2) :
    1 ≤ switchedVirtualAverage primes (fun hits => squareRoot hits ^ 2) ∅ /
      switchedVirtualSurvivalProduct primes := by
  apply (one_le_div (switchedVirtualSurvivalProduct_pos primes large)).mpr
  calc
    switchedVirtualSurvivalProduct primes ≤
        switchedVirtualSurvivalProduct primes * squareRoot ∅ ^ 2 := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left physical (switchedVirtualSurvivalProduct_pos primes large).le)
    _ ≤ _ := switchedVirtualAverage_ge_no_hits primes _ large (fun _ => sq_nonneg _) ∅

#print axioms switchedVirtualAverage_ge_no_hits
#print axioms switchedVirtualSquare_normalized_ge_one

end
end UnifiedSievePilot
