import ChenSections.MiddleRevisedCentralSelbergG7Convolution

namespace ChenSections.MiddleRevised

open Finset

noncomputable section

theorem upperSwitchSelbergPrime_coprime210_iff {p : ℕ} (prime : p.Prime) :
    p.Coprime 210 ↔ 7 < p := by
  rw [prime.coprime_iff_not_dvd]
  constructor
  · intro notDivides
    by_contra! below
    have check : ∀ q ∈ Icc 2 7, q.Prime → q ∣ 210 := by decide
    exact notDivides (check p (mem_Icc.mpr ⟨prime.two_le, below⟩) prime)
  · intro above divides
    have noSmall {n : ℕ} (positive : 0 < n) (upper : n ≤ 7) : ¬ p ∣ n := by
      intro divisor
      exact (not_le_of_gt above) ((Nat.le_of_dvd positive divisor).trans upper)
    have product : p ∣ (2 * 3 * 5 * 7 : ℕ) := divides
    simp only [prime.dvd_mul] at product
    rcases product with (((two | three) | five) | seven)
    · exact noSmall (by decide) (by decide) two
    · exact noSmall (by decide) (by decide) three
    · exact noSmall (by decide) (by decide) five
    · exact noSmall (by decide) (by decide) seven

private theorem selbergG7Coefficient_prime_pow_succ {p : ℕ} (prime : p.Prime) (power : ℕ) :
    upperSwitchSelbergG7Coefficient (p ^ (power + 1)) =
      if power = 0 ∧ p.Coprime 210 then 1 / ((p : ℝ) - 2) else 0 := by
  classical
  cases power with
  | zero =>
    simp [upperSwitchSelbergG7Coefficient_apply, prime.squarefree, upperSwitchSelbergWeight,
      prime.primeFactors]
  | succ power =>
    have notSquarefree : ¬ Squarefree (p ^ (power.succ + 1)) := by
      rw [Nat.squarefree_pow_iff prime.ne_one (by omega)]
      omega
    simp [upperSwitchSelbergG7Coefficient_apply, notSquarefree]

private theorem selbergG7Correction_prime_pow_recurrence {p : ℕ} (prime : p.Prime) (power : ℕ) :
    upperSwitchSelbergG7Correction (p ^ (power + 1)) =
      upperSwitchSelbergG7Coefficient (p ^ (power + 1)) -
        upperSwitchSelbergG7Coefficient (p ^ power) * upperSwitchSelbergHarmonicCoefficient p := by
  classical
  rw [upperSwitchSelbergG7Correction, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => upperSwitchSelbergG7Coefficient a *
      upperSwitchSelbergHarmonicCoefficient.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℝ) b),
    Nat.sum_divisors_prime_pow prime]
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply]
  have indices : ({0, 1} : Finset ℕ) ⊆ range (power + 1 + 1) := by
    intro exponent small
    simp only [mem_insert, mem_singleton] at small
    exact mem_range.mpr (by omega)
  rw [← sum_subset indices]
  · have quotient : p ^ (power + 1) / p = p ^ power := by
      rw [pow_succ, Nat.mul_div_cancel _ prime.pos]
    rw [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton]
    simp [quotient, ArithmeticFunction.moebius_apply_prime prime, sub_eq_add_neg]
  · intro exponent _ notSmall
    have nonzero : exponent ≠ 0 := by
      intro zero
      exact notSmall (by simp [zero])
    have notOne : exponent ≠ 1 := by
      intro one
      exact notSmall (by simp [one])
    simp [ArithmeticFunction.moebius_apply_prime_pow prime nonzero, notOne]

/-- The two nonconstant local coefficients are (2/[p(p-2)]) and
(-1/[p(p-2)]), and all positive powers at a prime of 210 vanish. -/
theorem upperSwitchSelbergG7Correction_prime_pow {p : ℕ} (prime : p.Prime) (power : ℕ) :
    upperSwitchSelbergG7Correction (p ^ (power + 1)) =
      if 7 < p then
        if power = 0 then 2 / ((p : ℝ) * ((p : ℝ) - 2))
        else if power = 1 then -1 / ((p : ℝ) * ((p : ℝ) - 2)) else 0
      else 0 := by
  classical
  rw [selbergG7Correction_prime_pow_recurrence prime, selbergG7Coefficient_prime_pow_succ prime]
  have coefficientOne := upperSwitchSelbergG7Coefficient_multiplicative.map_one
  by_cases good : 7 < p
  · have coprime := (upperSwitchSelbergPrime_coprime210_iff prime).mpr good
    have primeNonzero : (p : ℝ) ≠ 0 := by exact_mod_cast prime.ne_zero
    have primeLower : (7 : ℝ) < p := by exact_mod_cast good
    have differenceNonzero : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [ite_eq_left good, upperSwitchSelbergHarmonicCoefficient_apply, ite_eq_left coprime]
    cases power with
    | zero =>
      rw [ite_eq_left (show (0 : ℕ) = 0 ∧ p.Coprime 210 from ⟨rfl, coprime⟩)]
      simp [coefficientOne]
      field_simp [primeNonzero, differenceNonzero]
      ring
    | succ power =>
      rw [show p ^ power.succ = p ^ (power + 1) by rfl, selbergG7Coefficient_prime_pow_succ prime]
      cases power with
      | zero =>
        rw [ite_eq_left (show (0 : ℕ) = 0 ∧ p.Coprime 210 from ⟨rfl, coprime⟩)]
        simp
        field_simp [primeNonzero, differenceNonzero]
      | succ power =>
        simp
  · have notCoprime : ¬ p.Coprime 210 := fun coprime =>
      good ((upperSwitchSelbergPrime_coprime210_iff prime).mp coprime)
    simp [good, notCoprime]

#print axioms upperSwitchSelbergG7Correction_prime_pow

end

end ChenSections.MiddleRevised
