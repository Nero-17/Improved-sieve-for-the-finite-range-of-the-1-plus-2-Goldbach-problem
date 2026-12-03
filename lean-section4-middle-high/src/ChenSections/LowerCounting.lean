import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The pointwise ordinary sieve at the start of §2, before applying weights.
For a survivor all prime factors exceed the lower cutoff, so the two sets below
partition its prime factors at the upper cutoff. -/

namespace ChenSections.LowerCounting

open scoped BigOperators Classical

noncomputable def mediumPrimes (m : ℕ) (y : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => (q : ℝ) ≤ y

noncomputable def largePrimes (m : ℕ) (y : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => ¬ (q : ℝ) ≤ y

/-- The coefficient in equation (finite-score), on a surviving complement. -/
noncomputable def coefficient (m : ℕ) (y : ℝ) : ℝ :=
  1 - ((mediumPrimes m y).card +
    (((mediumPrimes m y).filter fun q => q * q ∣ m).card : ℝ)) / 2 -
    (((largePrimes m y).filter fun q => q * q ∣ m).card : ℝ)

theorem nonpositive_of_not_squarefree {m : ℕ} (hm : m ≠ 0) (y : ℝ)
    (h : ¬ Squarefree m) : coefficient m y ≤ 0 := by
  classical
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨q, hprime, hsquare⟩ := h
  have hmem : q ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans (dvd_mul_right q q) hsquare, hm⟩
  by_cases hle : (q : ℝ) ≤ y
  · have hmedium : q ∈ mediumPrimes m y := Finset.mem_filter.mpr ⟨hmem, hle⟩
    have hrep : q ∈ (mediumPrimes m y).filter (fun r => r * r ∣ m) :=
      Finset.mem_filter.mpr ⟨hmedium, hsquare⟩
    have h₁ : 1 ≤ (mediumPrimes m y).card := Finset.card_pos.mpr ⟨q, hmedium⟩
    have h₂ : 1 ≤ ((mediumPrimes m y).filter (fun r => r * r ∣ m)).card :=
      Finset.card_pos.mpr ⟨q, hrep⟩
    have h₃ : (1 : ℝ) ≤ (mediumPrimes m y).card := by exact_mod_cast h₁
    have h₄ : (1 : ℝ) ≤ ((mediumPrimes m y).filter (fun r => r * r ∣ m)).card := by
      exact_mod_cast h₂
    unfold coefficient
    linarith [Nat.cast_nonneg (((largePrimes m y).filter (fun r => r * r ∣ m)).card) (α := ℝ)]
  · have hlarge : q ∈ largePrimes m y := Finset.mem_filter.mpr ⟨hmem, hle⟩
    have hrep : q ∈ (largePrimes m y).filter (fun r => r * r ∣ m) :=
      Finset.mem_filter.mpr ⟨hlarge, hsquare⟩
    have h₁ : 1 ≤ ((largePrimes m y).filter (fun r => r * r ∣ m)).card :=
      Finset.card_pos.mpr ⟨q, hrep⟩
    have h₂ : (1 : ℝ) ≤ ((largePrimes m y).filter (fun r => r * r ∣ m)).card := by
      exact_mod_cast h₁
    unfold coefficient
    linarith [Nat.cast_nonneg (mediumPrimes m y).card (α := ℝ),
      Nat.cast_nonneg (((mediumPrimes m y).filter (fun r => r * r ∣ m)).card) (α := ℝ)]

theorem coefficient_of_squarefree {m : ℕ} (h : Squarefree m) (y : ℝ) :
    coefficient m y = 1 - (mediumPrimes m y).card / 2 := by
  classical
  have noSquare (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
      s.filter (fun q => q * q ∣ m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hq
    exact Nat.squarefree_iff_prime_squarefree.mp h q (Nat.mem_primeFactors.mp (hs hmem)).1 hdvd
  unfold coefficient
  rw [noSquare (mediumPrimes m y) (Finset.filter_subset _ _),
    noSquare (largePrimes m y) (Finset.filter_subset _ _)]
  simp

theorem card_partition (m : ℕ) (y : ℝ) :
    (mediumPrimes m y).card + (largePrimes m y).card = m.primeFactors.card := by
  apply Finset.card_filter_add_card_filter_not

/-- Three distinct prime divisors larger than the cutoff would already have
product greater than the complement. -/
theorem at_most_two_large {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 1 ≤ y)
    (hsize : (m : ℝ) < y ^ 3) : (largePrimes m y).card ≤ 2 := by
  classical
  by_contra! h
  have hcard : 3 ≤ (largePrimes m y).card := by omega
  have hprod : ∏ q ∈ largePrimes m y, q ∣ m :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd m)
  have hp : (∏ q ∈ largePrimes m y, q) ≤ m := Nat.le_of_dvd hm hprod
  have lower : ∏ _q ∈ largePrimes m y, y ≤ ∏ q ∈ largePrimes m y, (q : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => by linarith) fun q hq =>
      (lt_of_not_ge (Finset.mem_filter.mp hq).2).le
  have hprodCast : (∏ q ∈ largePrimes m y, (q : ℝ)) ≤ (m : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hp
  rw [Finset.prod_const] at lower
  exact (not_le_of_gt hsize) ((pow_le_pow_right₀ hy hcard).trans (lower.trans hprodCast))

theorem nonpositive_of_four_factors {m : ℕ} (hsq : Squarefree m) {y : ℝ}
    (hy : 1 ≤ y) (hsize : (m : ℝ) < y ^ 3) (hfour : 4 ≤ m.primeFactors.card) :
    coefficient m y ≤ 0 := by
  have hlarge := at_most_two_large (Nat.pos_of_ne_zero hsq.ne_zero) hy hsize
  have hsum := card_partition m y
  have hmedium : 2 ≤ (mediumPrimes m y).card := by omega
  have hreal : (2 : ℝ) ≤ (mediumPrimes m y).card := by exact_mod_cast hmedium
  rw [coefficient_of_squarefree hsq]
  linarith

/-- Classification of every positive ordinary contribution with at least three
distinct factors. Its two large primes can be counted in both orders. -/
theorem positive_triple {m : ℕ} (hm : 0 < m) {z y : ℝ} (hy : 1 ≤ y)
    (hsurvives : ∀ q ∈ m.primeFactors, z < (q : ℝ)) (hsize : (m : ℝ) < y ^ 3)
    (hthree : 3 ≤ m.primeFactors.card) (hpos : 0 < coefficient m y) :
    coefficient m y = 1 / 2 ∧ ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
      z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ y < (r : ℝ) ∧ y < (s : ℝ) ∧
      r ≠ s ∧ m = q * r * s := by
  classical
  have hsq : Squarefree m := by
    by_contra h
    exact (not_le_of_gt hpos) (nonpositive_of_not_squarefree hm.ne' y h)
  have hlarge := at_most_two_large hm hy hsize
  have hsum := card_partition m y
  rw [coefficient_of_squarefree hsq] at hpos ⊢
  have hc : (mediumPrimes m y).card < 2 := by
    have : ((mediumPrimes m y).card : ℝ) < 2 := by linarith
    exact_mod_cast this
  have h₁ : (mediumPrimes m y).card = 1 := by omega
  have h₂ : (largePrimes m y).card = 2 := by omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h₁
  obtain ⟨r, s, hrs, hrsSet⟩ := Finset.card_eq_two.mp h₂
  have mq : q ∈ mediumPrimes m y := by simp [hq]
  have lr : r ∈ largePrimes m y := by simp [hrsSet]
  have ls : s ∈ largePrimes m y := by simp [hrsSet]
  obtain ⟨qm, qy⟩ := Finset.mem_filter.mp mq
  obtain ⟨rm, ry⟩ := Finset.mem_filter.mp lr
  obtain ⟨sm, sy⟩ := Finset.mem_filter.mp ls
  have hqr : q ≠ r := by rintro rfl; exact ry qy
  have hqs : q ≠ s := by rintro rfl; exact sy qy
  have factors : m.primeFactors = {q, r, s} := by
    ext p
    constructor
    · intro hpm
      by_cases hpy : (p : ℝ) ≤ y
      · have hp : p ∈ mediumPrimes m y := Finset.mem_filter.mpr ⟨hpm, hpy⟩
        rw [hq, Finset.mem_singleton] at hp
        simp [hp]
      · have hp : p ∈ largePrimes m y := Finset.mem_filter.mpr ⟨hpm, hpy⟩
        rw [hrsSet] at hp
        exact Finset.mem_insert_of_mem hp
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  refine ⟨by norm_num [h₁], q, r, s, (Nat.mem_primeFactors.mp qm).1,
    (Nat.mem_primeFactors.mp rm).1, (Nat.mem_primeFactors.mp sm).1,
    hsurvives q qm, qy, lt_of_not_ge ry, lt_of_not_ge sy, hrs, ?_⟩
  calc
    m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ = q * r * s := by rw [factors]; simp [hrs, hqr, hqs, mul_assoc]

/-- Evenness and the coprimality condition remove the unsifted prime 2. -/
theorem survivor_prime_factors {N n : ℕ} (hN : Even N) (hn : n ≤ N)
    (hcop : n.Coprime N) {z : ℝ}
    (hsieve : ∀ q ∈ (N - n).primeFactors, q ≠ 2 → z < (q : ℝ)) :
    ∀ q ∈ (N - n).primeFactors, z < (q : ℝ) := by
  intro q hq
  apply hsieve q hq
  rintro rfl
  have h2 : 2 ∣ N - n := (Nat.mem_primeFactors.mp hq).2.1
  obtain ⟨k, hk⟩ := hN
  have hn' : 2 ∣ n := by omega
  have hN' : 2 ∣ N := by omega
  have hbad := Nat.dvd_gcd hn' hN'
  rw [hcop.gcd_eq_one] at hbad
  norm_num at hbad

/-- The upper cutoff of §2 makes the cube condition in the counting lemma uniform. -/
theorem lower_range_cube {N n : ℕ} (hN : 0 < N) (hlog : Real.log (N : ℝ) ≤ 43) :
    ((N - n : ℕ) : ℝ) < Real.exp (243 / 16) ^ 3 := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog' : Real.log (N : ℝ) < 3 * (243 / 16 : ℝ) := by linarith
  have hlt := (Real.log_lt_iff_lt_exp hNreal).mp hlog'
  have hsub : ((N - n : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N n
  calc
    ((N - n : ℕ) : ℝ) ≤ (N : ℝ) := hsub
    _ < Real.exp (3 * (243 / 16 : ℝ)) := hlt
    _ = Real.exp (243 / 16) ^ 3 := by
      simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (243 / 16 : ℝ) 3

/-- A switched triple has a unique medium prime and two distinct large primes.
Existence here treats the two orders as one charge. -/
def SwitchedTriple (m : ℕ) (z y : ℝ) : Prop :=
  ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧
    y < (r : ℝ) ∧ y < (s : ℝ) ∧ r ≠ s ∧ m = q * r * s

/-- The medium prime and the unordered pair of large primes are determined by
their product. This justifies the two orders in the switched sum, including at
the small-prime endpoint. -/
theorem switched_factorization_unique {q r s q' r' s' : ℕ} {y : ℝ}
    (hq : q.Prime) (hr : r.Prime)
    (hq' : q'.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hmedium : (q : ℝ) ≤ y) (hrLarge : y < (r' : ℝ)) (hsLarge : y < (s' : ℝ))
    (heq : q * r * s = q' * r' * s') :
    q = q' ∧ ((r = r' ∧ s = s') ∨ (r = s' ∧ s = r')) := by
  have hqdiv : q ∣ q' * r' * s' := by
    rw [← heq]
    exact dvd_trans (dvd_mul_right q r) (dvd_mul_right (q * r) s)
  have hsame : q = q' := by
    rcases hq.dvd_mul.mp hqdiv with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · exact (Nat.prime_dvd_prime_iff_eq hq hq').mp hd
      · have he := (Nat.prime_dvd_prime_iff_eq hq hr').mp hd
        subst r'
        linarith
    · have he := (Nat.prime_dvd_prime_iff_eq hq hs').mp hd
      subst s'
      linarith
  subst q'
  rw [mul_assoc, mul_assoc] at heq
  have hprod : r * s = r' * s' := Nat.eq_of_mul_eq_mul_left hq.pos heq
  have hrdiv : r ∣ r' * s' := hprod ▸ dvd_mul_right r s
  refine ⟨rfl, ?_⟩
  rcases hr.dvd_mul.mp hrdiv with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hr hr').mp hd
    subst r'
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos hprod⟩
  · have he := (Nat.prime_dvd_prime_iff_eq hr hs').mp hd
    subst s'
    rw [mul_comm r' r] at hprod
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos hprod⟩

theorem quarter_per_order {r s : ℕ} (hne : r ≠ s) (weight : ℝ) :
    ∑ _ ∈ ({(r, s), (s, r)} : Finset (ℕ × ℕ)), weight / 4 = weight / 2 := by
  have hp : (r, s) ≠ (s, r) := fun he => hne (congrArg Prod.fst he)
  simp [hp]
  ring

theorem pointwise_switch_bound {m : ℕ} (hm : 0 < m) {z y : ℝ} (hy : 1 ≤ y)
    (hsurvives : ∀ q ∈ m.primeFactors, z < (q : ℝ)) (hsize : (m : ℝ) < y ^ 3) :
    coefficient m y ≤
      (if Squarefree m ∧ m.primeFactors.card ≤ 2 then (1 : ℝ) else 0) +
      (if SwitchedTriple m z y then (1 / 2 : ℝ) else 0) := by
  classical
  by_cases hs : Squarefree m
  · by_cases hc : m.primeFactors.card ≤ 2
    · rw [ite_eq_left ⟨hs, hc⟩, coefficient_of_squarefree hs]
      split_ifs <;> linarith [Nat.cast_nonneg (mediumPrimes m y).card (α := ℝ)]
    · rw [ite_eq_right (fun h => hc h.2), zero_add]
      by_cases hpos : 0 < coefficient m y
      · obtain ⟨heq, htriple⟩ := positive_triple hm hy hsurvives hsize (by omega) hpos
        rw [ite_eq_left (show SwitchedTriple m z y from htriple), heq]
      · split_ifs <;> linarith
  · rw [ite_eq_right (fun h => hs h.1), zero_add]
    have hnonpos := nonpositive_of_not_squarefree hm.ne' y hs
    split_ifs <;> linarith

/-- Any nonnegative weights on surviving complements inherit the finite switch
bound by summation. The unit can be removed before using this result. -/
theorem weighted_switch_bound (complements : Finset ℕ) (weight : ℕ → ℝ)
    {z y : ℝ} (hy : 1 ≤ y) (hweight : ∀ m ∈ complements, 0 ≤ weight m)
    (hpositive : ∀ m ∈ complements, 0 < m)
    (hsurvives : ∀ m ∈ complements, ∀ q ∈ m.primeFactors, z < (q : ℝ))
    (hsize : ∀ m ∈ complements, (m : ℝ) < y ^ 3) :
    ∑ m ∈ complements, weight m * coefficient m y ≤
      (∑ m ∈ complements.filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ 2), weight m) +
      (∑ m ∈ complements.filter (fun m => SwitchedTriple m z y), weight m) / 2 := by
  classical
  calc
    _ ≤ ∑ m ∈ complements, weight m *
        ((if Squarefree m ∧ m.primeFactors.card ≤ 2 then (1 : ℝ) else 0) +
         (if SwitchedTriple m z y then (1 / 2 : ℝ) else 0)) :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
        (pointwise_switch_bound (hpositive m hm) hy (hsurvives m hm) (hsize m hm)) (hweight m hm)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_filter, mul_ite,
        mul_one, mul_zero, div_eq_mul_inv, one_mul, Finset.sum_mul, ite_mul, zero_mul]

/-- Relevant sieve primes up to the largest possible complement. -/
noncomputable def sievePrimes (M : ℕ) (z : ℝ) (P : ℕ → Prop) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun q => q.Prime ∧ z < (q : ℝ) ∧ P q

private theorem divisors_in_sieve {m M : ℕ} (hm : 0 < m) (hM : m ≤ M)
    {z : ℝ} (hsurvives : ∀ q ∈ m.primeFactors, z < (q : ℝ)) (P : ℕ → Prop) :
    (sievePrimes M z P).filter (fun q => q ∣ m) = m.primeFactors.filter P := by
  classical
  ext q
  simp only [sievePrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hprime, _, hP⟩, hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hm.ne'⟩, hP⟩
  · rintro ⟨hq, hP⟩
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨⟨by have := Nat.le_of_dvd hm hd; omega, hprime, hsurvives q hq, hP⟩, hd⟩

private theorem square_divisors_in_sieve {m M : ℕ} (hm : 0 < m) (hM : m ≤ M)
    {z : ℝ} (hsurvives : ∀ q ∈ m.primeFactors, z < (q : ℝ)) (P : ℕ → Prop) :
    (sievePrimes M z P).filter (fun q => q * q ∣ m) =
      (m.primeFactors.filter P).filter (fun q => q * q ∣ m) := by
  classical
  rw [← divisors_in_sieve hm hM hsurvives P]
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hq2⟩
    exact ⟨⟨hq, dvd_trans (dvd_mul_right q q) hq2⟩, hq2⟩
  · exact fun h => ⟨h.1.1, h.2⟩

/-- S(A_d,z) when the finite index set already consists of the survivors. -/
noncomputable def divisibilityWeight (complements : Finset ℕ) (weight : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ complements, if d ∣ m then weight m else 0

private theorem divisibility_double_count (complements primes : Finset ℕ)
    (weight : ℕ → ℝ) (modulus : ℕ → ℕ) :
    ∑ q ∈ primes, divisibilityWeight complements weight (modulus q) =
      ∑ m ∈ complements, weight m * ((primes.filter (fun q => modulus q ∣ m)).card : ℝ) := by
  classical
  unfold divisibilityWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-- Switching the two finite summations in the manuscript's equation
(finite-score) gives exactly the pointwise coefficient used above. The upper
bound M may be any bound for the complements in the sum. -/
theorem ordinary_score_identity (complements : Finset ℕ) (weight : ℕ → ℝ)
    {M : ℕ} {z y : ℝ} (hpositive : ∀ m ∈ complements, 0 < m)
    (hM : ∀ m ∈ complements, m ≤ M)
    (hsurvives : ∀ m ∈ complements, ∀ q ∈ m.primeFactors, z < (q : ℝ)) :
    (∑ m ∈ complements, weight m * coefficient m y) =
      divisibilityWeight complements weight 1 -
      (∑ q ∈ sievePrimes M z (fun q => (q : ℝ) ≤ y),
        (divisibilityWeight complements weight q + divisibilityWeight complements weight (q*q))) / 2 -
      ∑ q ∈ sievePrimes M z (fun q => ¬ (q : ℝ) ≤ y), divisibilityWeight complements weight (q*q) := by
  classical
  rw [Finset.sum_add_distrib, divisibility_double_count complements _ weight (fun q => q),
    divisibility_double_count complements _ weight (fun q => q*q),
    divisibility_double_count complements _ weight (fun q => q*q)]
  simp only [divisibilityWeight, one_dvd, ite_true, div_eq_mul_inv, Finset.sum_mul,
    add_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [divisors_in_sieve (hpositive m hm) (hM m hm) (hsurvives m hm),
    square_divisors_in_sieve (hpositive m hm) (hM m hm) (hsurvives m hm),
    square_divisors_in_sieve (hpositive m hm) (hM m hm) (hsurvives m hm)]
  unfold coefficient mediumPrimes largePrimes
  ring_nf
  congr 8

/-- On the squarefree terms the distinct-prime count in the pointwise sieve
agrees with the multiplicity count Ω appearing in the proposition. -/
theorem card_eq_omega {m : ℕ} (hsq : Squarefree m) :
    m.primeFactors.card = m.primeFactorsList.length := by
  rw [← Nat.toFinset_factors]
  exact List.toFinset_card_of_nodup hsq.nodup_primeFactorsList

/-- The total quadratic prime weight below the sieve cutoff, counted once per
prime, is at most the small-prime endpoint charge of §2. -/
theorem small_prime_endpoint (primes : Finset ℕ) {N : ℕ} (hN : 0 < N)
    {z : ℝ} (hz : 0 ≤ z)
    (hprimes : ∀ p ∈ primes, p.Prime ∧ p < N ∧ (p : ℝ) ≤ z) :
    ∑ p ∈ primes, Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ)) ≤
      Real.log (N : ℝ) * z ^ 2 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from hN))
  have hsub : primes ⊆ Finset.Icc 1 ⌊z⌋₊ := by
    intro p hp
    obtain ⟨hprime, _, hpz⟩ := hprimes p hp
    exact Finset.mem_Icc.mpr ⟨hprime.one_le, Nat.le_floor hpz⟩
  have hcardNat : primes.card ≤ ⌊z⌋₊ := by simpa using Finset.card_le_card hsub
  have hcard : (primes.card : ℝ) ≤ z :=
    (show (primes.card : ℝ) ≤ (⌊z⌋₊ : ℕ) by exact_mod_cast hcardNat).trans (Nat.floor_le hz)
  calc
    _ ≤ ∑ _p ∈ primes, Real.log (N : ℝ) * (z / (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, hpN, hpz⟩ := hprimes p hp
      have hpr : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hpr1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
      have hpNr : (p : ℝ) ≤ N := by exact_mod_cast hpN.le
      have hpdiv : (0 : ℝ) ≤ p / (N : ℝ) := div_nonneg hpr.le hNr.le
      calc
        _ ≤ Real.log (p : ℝ) * (p / (N : ℝ)) :=
          mul_le_of_le_one_right (mul_nonneg (Real.log_nonneg hpr1) hpdiv) (by linarith)
        _ ≤ Real.log (N : ℝ) * (z / (N : ℝ)) :=
          mul_le_mul (Real.log_le_log hpr hpNr) (div_le_div_of_nonneg_right hpz hNr.le) hpdiv hlog
    _ = (primes.card : ℝ) * (Real.log (N : ℝ) * (z / (N : ℝ))) := by simp
    _ ≤ z * (Real.log (N : ℝ) * (z / (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hlog (div_nonneg hz hNr.le))
    _ = _ := by ring

/-- Positivity of the exact sum in Proposition 1 yields the stated representation. -/
theorem representation_of_positive_weight (N : ℕ)
    (hpos : 0 < ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N ∧
      2 ≤ N - p ∧ Squarefree (N - p) ∧ (N - p).primeFactorsList.length ≤ 2),
      Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ))) :
    ∃ p m : ℕ, N = p + m ∧ p.Prime ∧ 2 ≤ m ∧ Squarefree m ∧
      m.primeFactorsList.length ≤ 2 := by
  classical
  by_contra hn
  have hempty : (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N ∧
      2 ≤ N - p ∧ Squarefree (N - p) ∧ (N - p).primeFactorsList.length ≤ 2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpN, hprime, _, htwo, hsq, hlen⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hpN
    exact hn ⟨p, N - p, by omega, hprime, htwo, hsq, hlen⟩
  simp [hempty] at hpos

end ChenSections.LowerCounting
