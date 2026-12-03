import ChenSections.Manuscript
import ChenSections.LowerCounting

/-! The arithmetic reduction of the finite-score estimate in §2. The ordinary
sum here already has its prime powers and unit complement removed. -/

namespace ChenSections.LowerArithmetic

open Manuscript LowerCounting
open scoped BigOperators Classical
noncomputable section

def ordinaryCutoff : ℝ := Real.exp (65 / 16)
def mediumCutoff : ℝ := Real.exp (243 / 16)

def primeWeight (N p : ℕ) : ℝ :=
  Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ))

def survivingPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun p => p.Prime ∧ p.Coprime N ∧ 2 ≤ N - p ∧
    ∀ q ∈ (N - p).primeFactors, q ≠ 2 → ordinaryCutoff < (q : ℝ)

def survivingComplements (N : ℕ) : Finset ℕ :=
  (survivingPrimes N).image (N - ·)

/-- The ordinary score in (finite-score), after charging the proper prime
powers and the unit. Each divisibility weight is evaluated on actual N-p. -/
def ordinaryPrimeScore (N : ℕ) : ℝ :=
  let progression := divisibilityWeight (survivingComplements N) (fun m => primeWeight N (N - m))
  progression 1 -
    (∑ q ∈ sievePrimes N ordinaryCutoff (fun q => (q : ℝ) ≤ mediumCutoff),
      (progression q + progression (q*q))) / 2 -
    ∑ q ∈ sievePrimes N ordinaryCutoff (fun q => ¬(q : ℝ) ≤ mediumCutoff), progression (q*q)

/-- The exact half charge on the bad triples, counted once per prime p=N-qrs. -/
def sharpSwitchedHalfCharge (N : ℕ) : ℝ :=
  (∑ p ∈ (survivingPrimes N).filter (fun p =>
    SwitchedTriple (N-p) ordinaryCutoff mediumCutoff), primeWeight N p) / 2

private theorem lt_of_survives {N p : ℕ} (hp : p ∈ survivingPrimes N) : p < N :=
  Finset.mem_range.mp (Finset.mem_filter.mp hp).1

private theorem complement_survives {N p : ℕ} (hN : Even N) (hp : p ∈ survivingPrimes N) :
    ∀ q ∈ (N-p).primeFactors, ordinaryCutoff < (q : ℝ) :=
  survivor_prime_factors hN (lt_of_survives hp).le
    (Finset.mem_filter.mp hp).2.2.1 (Finset.mem_filter.mp hp).2.2.2.2

private theorem primeWeight_nonneg {N p : ℕ} (hp : p.Prime) (hpN : p < N) :
    0 ≤ primeWeight N p := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le p) hpN)
  have hq : (p : ℝ) / N ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hpN.le)
  exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
    (div_nonneg (Nat.cast_nonneg _) hNr.le)) (sub_nonneg.mpr hq)

theorem ordinaryPrimeScore_eq_sum (N : ℕ) (he : Even N) :
    ordinaryPrimeScore N =
      ∑ p ∈ survivingPrimes N, primeWeight N p * coefficient (N-p) mediumCutoff := by
  classical
  have hpos (m : ℕ) (hm : m ∈ survivingComplements N) : 0 < m := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.sub_pos_of_lt (lt_of_survives hp)
  have hbound (m : ℕ) (hm : m ∈ survivingComplements N) : m ≤ N := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.sub_le N p
  have hsift (m : ℕ) (hm : m ∈ survivingComplements N) :
      ∀ q ∈ m.primeFactors, ordinaryCutoff < (q : ℝ) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact complement_survives he hp
  unfold ordinaryPrimeScore
  rw [← ordinary_score_identity _ _ hpos hbound hsift]
  unfold survivingComplements
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.sub_sub_self (lt_of_survives hp).le]
  · intro p hp p' hp' hpp
    have := lt_of_survives hp
    have := lt_of_survives hp'
    change N - p = N - p' at hpp
    omega

/-- Concrete lower bound for the very sum in the lower proposition. The upper
endpoint alone implies the cube cutoff needed in the counting argument. -/
theorem ordinary_sub_sharpSwitch_le_lowerWeight (N : ℕ) (he : Even N)
    (hlog : Real.log (N : ℝ) ≤ 43) :
    ordinaryPrimeScore N - sharpSwitchedHalfCharge N ≤ lowerWeight N := by
  classical
  have hy : 1 ≤ mediumCutoff := Real.one_le_exp (by norm_num)
  have hpoint (p : ℕ) (hp : p ∈ survivingPrimes N) :=
    pointwise_switch_bound (Nat.sub_pos_of_lt (lt_of_survives hp)) hy (complement_survives he hp)
      (lower_range_cube (n := p) (lt_of_le_of_lt (Nat.zero_le p) (lt_of_survives hp)) hlog)
  have hsum := Finset.sum_le_sum (s := survivingPrimes N) (fun p hp =>
    mul_le_mul_of_nonneg_left (hpoint p hp)
      (primeWeight_nonneg (Finset.mem_filter.mp hp).2.1 (lt_of_survives hp)))
  have hsubset : (survivingPrimes N).filter (fun p => Squarefree (N-p) ∧
      (N-p).primeFactors.card ≤ 2) ⊆ (countedPrimes N).filter (fun p => p.Coprime N) := by
    intro p hp
    obtain ⟨hp, hsq, htwo⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpN, hprime, hcop, hm, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpN, hprime, hm, hsq,
      (card_eq_omega hsq) ▸ htwo⟩, hcop⟩
  have hgood : (∑ p ∈ (survivingPrimes N).filter (fun p => Squarefree (N-p) ∧
      (N-p).primeFactors.card ≤ 2), primeWeight N p) ≤ lowerWeight N := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro p hp _
    obtain ⟨hpN, hprime, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    exact primeWeight_nonneg hprime (Finset.mem_range.mp hpN)
  rw [ordinaryPrimeScore_eq_sum N he, sub_le_iff_le_add]
  apply hsum.trans
  apply le_trans _ (add_le_add hgood (le_refl (sharpSwitchedHalfCharge N)))
  simp only [sharpSwitchedHalfCharge, Finset.sum_filter, mul_add, mul_ite,
    mul_one, mul_zero, Finset.sum_add_distrib, div_eq_mul_inv, one_mul,
    Finset.sum_mul, ite_mul, zero_mul, le_refl]

end
end ChenSections.LowerArithmetic
