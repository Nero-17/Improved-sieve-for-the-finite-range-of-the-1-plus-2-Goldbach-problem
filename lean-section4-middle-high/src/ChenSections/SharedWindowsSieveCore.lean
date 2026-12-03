import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! A composite witness may omit an integer only after Lean checks a proper
divisor. Every other integer is charged its upward-rounded reciprocal.
The binary tree separates packed 10-bit witnesses without primality testing. -/
namespace ChenSections.WindowSieve

open Finset

def rounded (n : ℕ) := (10^12+n-1)/n

def mass (lo hi : ℕ) : ℕ := ∑ n ∈ Ico lo hi, if n.Prime then rounded n else 0

def checked (n witness : ℕ) : ℕ :=
  if 1 < witness ∧ witness < n ∧ n % witness = 0 then 0 else rounded n

def checkBlock : ℕ → ℕ → ℕ → ℕ
  | 0, lo, packed => checked lo packed
  | k+1, lo, packed =>
      checkBlock k lo (packed % (1 <<< (10*2^k))) +
      checkBlock k (lo+2^k) (packed >>> (10*2^k))

private theorem prime_le_checked (n witness : ℕ) :
    (if n.Prime then rounded n else 0) ≤ checked n witness := by
  by_cases hp : n.Prime
  · have hn : ¬(1 < witness ∧ witness < n ∧ n % witness = 0) := by
      rintro ⟨h₁,h₂,h₃⟩
      have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃)
      omega
    simp [hp, checked, hn]
  · simp [hp]

theorem append {a b c x y : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : mass a b ≤ x) (h₂ : mass b c ≤ y) : mass a c ≤ x+y := by
  unfold mass at *
  rw [← Finset.sum_Ico_consecutive _ hab hbc]
  exact Nat.add_le_add h₁ h₂

private theorem validBlock (k lo packed : ℕ) : mass lo (lo+2^k) ≤ checkBlock k lo packed := by
  induction k generalizing lo packed with
  | zero => simpa [checkBlock,mass] using prime_le_checked lo packed
  | succ k ih =>
    rw [show lo+2^(k+1) = lo+2^k+2^k by simp [pow_succ, Nat.mul_two, Nat.add_assoc], checkBlock]
    exact append (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (ih lo _) (ih (lo+2^k) _)

theorem certify (k lo packed budget : ℕ) (h : checkBlock k lo packed = budget) :
    mass lo (lo+2^k) ≤ budget := h ▸ validBlock k lo packed

end ChenSections.WindowSieve
