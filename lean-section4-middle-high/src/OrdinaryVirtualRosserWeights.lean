import OrdinaryVirtualCRTProjection
import OrdinaryCRTAverage

namespace UnifiedSievePilot

open Finset Real
open ChenSections.LowerSwitchedProofCharacters (modulus modulus_dvd_iff)
open ChenSections.LowerSwitchedProofProjection (totient_modulus)
open scoped BigOperators Classical

noncomputable section

def ordinaryVirtualHit (active : Finset ℕ) (complement p : ℕ) : ℝ :=
  if p ∈ active then primeDivisibility complement p
  else if 2 < p then ordinaryPrimeDensity p else 0

theorem ordinaryVirtualHit_nonneg (active : Finset ℕ) (complement p : ℕ) :
    0 ≤ ordinaryVirtualHit active complement p := by
  unfold ordinaryVirtualHit
  split_ifs with member large
  · unfold primeDivisibility; split_ifs <;> norm_num
  · have bound : (2 : ℝ) < p := by exact_mod_cast large
    unfold ordinaryPrimeDensity
    exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl

theorem ordinaryVirtualHit_le_one (active : Finset ℕ) (complement p : ℕ) :
    ordinaryVirtualHit active complement p ≤ 1 := by
  unfold ordinaryVirtualHit
  split_ifs with member large
  · unfold primeDivisibility; split_ifs <;> norm_num
  · have bound : (2 : ℝ) < p := by exact_mod_cast large
    unfold ordinaryPrimeDensity
    exact (div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
  · norm_num

theorem ordinaryTotient_real_prod (primes : Finset ℕ) (prime : ∀ p ∈ primes, p.Prime) :
    ((modulus primes).totient : ℝ) = ∏ p ∈ primes, ((p : ℝ) - 1) := by
  apply Complex.ofReal_injective
  push_cast
  exact totient_modulus primes prime

private theorem virtualHit_phi_product (active divisor : Finset ℕ) (complement : ℕ)
    (prime : ∀ p ∈ divisor, p.Prime) (large : ∀ p ∈ divisor, 2 < p) :
    ((modulus divisor).totient : ℝ) * ∏ p ∈ divisor, ordinaryVirtualHit active complement p =
      ((modulus (divisor ∩ active)).totient : ℝ) *
        if modulus (divisor ∩ active) ∣ complement then (1 : ℝ) else 0 := by
  let selected := divisor ∩ active
  have selectedPrime (p : ℕ) (member : p ∈ selected) : p.Prime :=
    prime p (mem_inter.mp member).1
  have rewritten : divisor.filter (· ∈ active) = selected := by
    ext p
    simp [selected]
  have compare : ∏ p ∈ divisor, ((p : ℝ) - 1) * ordinaryVirtualHit active complement p =
      ∏ p ∈ selected, ((p : ℝ) - 1) * primeDivisibility complement p := by
    rw [← rewritten, prod_filter]
    apply prod_congr rfl
    intro p member
    by_cases retained : p ∈ active
    · simp [ordinaryVirtualHit, retained]
    · have bound : (2 : ℝ) < p := by exact_mod_cast large p member
      have nonzero : (p : ℝ) - 1 ≠ 0 := by linarith
      simp [ordinaryVirtualHit, retained, large p member, ordinaryPrimeDensity, nonzero]
  rw [ordinaryTotient_real_prod divisor prime, ← prod_mul_distrib, compare, prod_mul_distrib,
    ← ordinaryTotient_real_prod selected selectedPrime]
  change _ = ((modulus selected).totient : ℝ) * _
  congr 1
  by_cases divides : modulus selected ∣ complement
  · rw [ite_eq_left divides]
    apply prod_eq_one
    intro p inside
    simp [primeDivisibility, (modulus_dvd_iff selected selectedPrime _).mp divides p inside]
  · rw [ite_eq_right divides]
    have witness : ¬ ∀ p ∈ selected, p ∣ complement :=
      fun all => divides ((modulus_dvd_iff selected selectedPrime _).mpr all)
    push Not at witness
    obtain ⟨p, inside, fails⟩ := witness
    exact prod_eq_zero inside (by simp [primeDivisibility, fails])

/-- Multiplying a virtual signed probability by the full totient leaves the
ordinary indicator at the active part of the divisor. -/
theorem ordinaryVirtualCRT_term (active divisor : Finset ℕ) (complement : ℕ)
    (prime : ∀ p ∈ divisor, p.Prime) (large : ∀ p ∈ divisor, 2 < p) (probability : ℝ) :
    probability * ((-1 : ℝ) ^ divisor.card / ((modulus divisor).totient : ℝ)) *
      (((modulus (divisor ∩ active)).totient : ℝ) *
        if modulus (divisor ∩ active) ∣ complement then (1 : ℝ) else 0) =
      probability * ∏ p ∈ divisor, -ordinaryVirtualHit active complement p := by
  have modulusPositive : 0 < modulus divisor := prod_pos (fun p member => (prime p member).pos)
  have denom : ((modulus divisor).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr modulusPositive).ne'
  rw [← virtualHit_phi_product active divisor complement prime large]
  have signs : ∏ p ∈ divisor, -ordinaryVirtualHit active complement p =
      (-1 : ℝ) ^ divisor.card * ∏ p ∈ divisor, ordinaryVirtualHit active complement p := by
    have localSign (p : ℕ) : -ordinaryVirtualHit active complement p =
        (-1 : ℝ) * ordinaryVirtualHit active complement p := by ring
    simp_rw [localSign]
    rw [prod_mul_distrib, prod_const]
  rw [signs]
  field_simp [denom]

#print axioms ordinaryVirtualCRT_term

end
end UnifiedSievePilot
