import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The ordinary sieve in Section 2, from the pointwise weights to the
aggregation of the printed row bounds in the first cell. -/

namespace ChenSections.LowerOrdinary

/-- Coefficient of a surviving complement in (finite-score). The sieve before
this step has already removed the small prime factors. -/
noncomputable def ordinaryCoefficient (m : ℕ) (z y : ℝ) : ℝ :=
  1 - ((m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y)).card : ℝ) / 2
    - ((m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ q ^ 2 ∣ m)).card : ℝ) / 2
    - ((m.primeFactors.filter (fun q : ℕ => y < (q : ℝ) ∧ q ^ 2 ∣ m)).card : ℝ)

theorem repeated_prime_weight_nonpos {m q : ℕ} {z y : ℝ}
    (hq : q ∈ m.primeFactors) (hz : z < (q : ℝ)) (hsq : q ^ 2 ∣ m) :
    ordinaryCoefficient m z y ≤ 0 := by
  unfold ordinaryCoefficient
  by_cases hy : (q : ℝ) ≤ y
  · have h₁ : 1 ≤ (m.primeFactors.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ y)).card :=
      Finset.card_pos.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, hz, hy⟩⟩
    have h₂ : 1 ≤ (m.primeFactors.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ y ∧ p ^ 2 ∣ m)).card :=
      Finset.card_pos.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, hz, hy, hsq⟩⟩
    have h₁' := Nat.cast_le (α := ℝ) |>.2 h₁
    have h₂' := Nat.cast_le (α := ℝ) |>.2 h₂
    push_cast at h₁' h₂'
    linarith [show (0 : ℝ) ≤
      ((m.primeFactors.filter (fun p : ℕ => y < (p : ℝ) ∧ p ^ 2 ∣ m)).card : ℝ) by positivity]
  · have h₃ : 1 ≤ (m.primeFactors.filter (fun p : ℕ => y < (p : ℝ) ∧ p ^ 2 ∣ m)).card :=
      Finset.card_pos.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hy, hsq⟩⟩
    have h₃' := Nat.cast_le (α := ℝ) |>.2 h₃
    push_cast at h₃'
    linarith [show (0 : ℝ) ≤
      ((m.primeFactors.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ y)).card : ℝ) by positivity,
      show (0 : ℝ) ≤
      ((m.primeFactors.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ y ∧ p ^ 2 ∣ m)).card : ℝ)
        by positivity]

theorem nonsquarefree_survivor_weight_nonpos {m : ℕ} {z y : ℝ} (hm : m ≠ 0)
    (hsift : ∀ p ∈ m.primeFactors, z < (p : ℝ)) (hsq : ¬Squarefree m) :
    ordinaryCoefficient m z y ≤ 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hd⟩ := hsq
  have hdiv : p ∣ m := dvd_trans (dvd_mul_right p p) hd
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hm⟩
  exact repeated_prime_weight_nonpos hmem (hsift p hmem) (by simpa [pow_two] using hd)

theorem squarefree_survivor_weight {m : ℕ} {z y : ℝ} (hsq : Squarefree m) :
    ordinaryCoefficient m z y =
      1 - ((m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y)).card : ℝ) / 2 := by
  have hfree : ∀ p ∈ m.primeFactors, ¬p ^ 2 ∣ m := by
    intro p hp hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p (Nat.mem_primeFactors.mp hp).1)
      (by simpa [pow_two] using hdiv)
  have h₁ : m.primeFactors.filter
      (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ q ^ 2 ∣ m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, _, _, hd⟩ := Finset.mem_filter.mp hp
    exact hfree p hp hd
  have h₂ : m.primeFactors.filter (fun q : ℕ => y < (q : ℝ) ∧ q ^ 2 ∣ m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, _, hd⟩ := Finset.mem_filter.mp hp
    exact hfree p hp hd
  simp [ordinaryCoefficient, h₁, h₂]

theorem two_middle_factors_weight_nonpos {m q r : ℕ} {z y : ℝ}
    (hq : q ∈ m.primeFactors) (hr : r ∈ m.primeFactors) (hqr : q ≠ r)
    (hqz : z < (q : ℝ)) (hrz : z < (r : ℝ))
    (hqy : (q : ℝ) ≤ y) (hry : (r : ℝ) ≤ y) : ordinaryCoefficient m z y ≤ 0 := by
  have hsub : ({q, r} : Finset ℕ) ⊆
      m.primeFactors.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ y) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hq, hqz, hqy⟩
    · exact Finset.mem_filter.mpr ⟨hr, hrz, hry⟩
  have hcard := Finset.card_le_card hsub
  simp [hqr] at hcard
  have hcard' := Nat.cast_le (α := ℝ) |>.2 hcard
  push_cast at hcard'
  unfold ordinaryCoefficient
  linarith [show (0 : ℝ) ≤
    ((m.primeFactors.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ y ∧ p ^ 2 ∣ m)).card : ℝ)
      by positivity, show (0 : ℝ) ≤
    ((m.primeFactors.filter (fun p : ℕ => y < (p : ℝ) ∧ p ^ 2 ∣ m)).card : ℝ) by positivity]

/-- A squarefree survivor with four ordered factors has two factors at most y.
The four factors may be any four amongst a larger collection. -/
theorem second_factor_le_of_four {z y N q r s t : ℝ}
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hq : z ≤ q) (hrs : r ≤ s) (hst : s ≤ t)
    (hprod : q * r * s * t ≤ N) (hsize : N < z * y ^ 3) : r ≤ y := by
  by_contra! h
  have hyr := h.le
  have hys := hyr.trans hrs
  have hyt := hys.trans hst
  have h₁ := mul_le_mul hq hyr hy (hz.trans hq)
  have h₂ := mul_le_mul h₁ hys hy (mul_nonneg (hz.trans hq) (hy.trans hyr))
  have h₃ := mul_le_mul h₂ hyt hy
    (mul_nonneg (mul_nonneg (hz.trans hq) (hy.trans hyr)) (hy.trans hys))
  nlinarith only [h₃, hprod, hsize]

theorem first_factor_le_of_three {y N q r s : ℝ}
    (hy : 0 ≤ y) (hqr : q ≤ r) (hrs : r ≤ s) (hprod : q * r * s ≤ N)
    (hsize : N < y ^ 3) : q ≤ y := by
  by_contra! h
  have hyr := h.le.trans hqr
  have h₁ := mul_le_mul h.le hyr hy (hy.trans h.le)
  have h₂ := mul_le_mul h₁ (hyr.trans hrs) hy
    (mul_nonneg (hy.trans h.le) (hy.trans hyr))
  nlinarith only [h₂, hprod, hsize]

theorem quadratic_weight_bounds {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
  ⟨mul_nonneg h₀ (sub_nonneg.mpr h₁), by nlinarith [sq_nonneg (t - 1 / 2)]⟩

/-- The pointwise second-order Bonferroni weight for r divisors in the
second block, with subtraction in the integers. -/
theorem second_order_bonferroni (r : ℕ) :
    (if r = 0 then (1 : ℤ) else 0) ≤ 1 - (r : ℤ) + (r.choose 2 : ℤ) := by
  cases r with
  | zero => norm_num
  | succ r =>
    cases r with
    | zero => norm_num
    | succ r =>
      have h : r + 1 ≤ (r + 1 + 1).choose 2 := by
        rw [Nat.choose_succ_succ]
        simp
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ]
      omega

/-- Sum of the density products over unordered pairs of positions. -/
def pairMass : List ℝ → ℝ
  | [] => 0
  | g :: gs => g * gs.sum + pairMass gs

def truncatedMass (gs : List ℝ) : ℝ := 1 - gs.sum + pairMass gs

def survivalMass : List ℝ → ℝ
  | [] => 1
  | g :: gs => (1 - g) * survivalMass gs

theorem adjoining_density (g : ℝ) (gs : List ℝ) :
    truncatedMass (g :: gs) - (1 - g) * truncatedMass gs = g * pairMass gs := by
  simp [truncatedMass, pairMass]
  ring

theorem pairMass_nonneg (gs : List ℝ) (h : ∀ x ∈ gs, 0 ≤ x) : 0 ≤ pairMass gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := h g (by simp)
    have hgs : ∀ x ∈ gs, 0 ≤ x := fun x hx => h x (by simp [hx])
    exact add_nonneg (mul_nonneg hg (List.sum_nonneg hgs)) (ih hgs)

theorem survivalMass_le_truncatedMass (gs : List ℝ) (h : ∀ x ∈ gs, 0 ≤ x ∧ x ≤ 1) :
    survivalMass gs ≤ truncatedMass gs := by
  induction gs with
  | nil => norm_num [survivalMass, truncatedMass, pairMass]
  | cons g gs ih =>
    have hg := h g (by simp)
    have hgs : ∀ x ∈ gs, 0 ≤ x ∧ x ≤ 1 := fun x hx => h x (by simp [hx])
    have hpair := mul_nonneg hg.1 (pairMass_nonneg gs fun x hx => (hgs x hx).1)
    have hprod := mul_le_mul_of_nonneg_left (ih hgs) (sub_nonneg.mpr hg.2)
    change (1 - g) * survivalMass gs ≤ _
    linarith [adjoining_density g gs]

theorem normalized_principal_increment {g : ℝ} {gs : List ℝ}
    (hg : g < 1) (hprod : 0 < survivalMass gs) :
    truncatedMass (g :: gs) / survivalMass (g :: gs) -
        truncatedMass gs / survivalMass gs =
      g * pairMass gs / ((1 - g) * survivalMass gs) := by
  rw [show truncatedMass (g :: gs) = (1 - g) * truncatedMass gs + g * pairMass gs
    by linarith [adjoining_density g gs]]
  simp only [survivalMass]
  field_simp [ne_of_gt hprod, ne_of_gt (sub_pos.mpr hg)]
  ring

theorem conductor_mass_identity {p : ℝ} (hp : 2 < p) :
    (1 / (p - 1)) * (p - 2) = 1 - 1 / (p - 1) := by
  field_simp [ne_of_gt (by linarith : 0 < p - 1)]
  ring

/-- Cancellation of the factors p−2 from primitive character counts
against the reciprocal totient factors, for every head conductor. -/
theorem conductor_mass_product (P S : Finset ℕ) (hS : S ⊆ P)
    (hP : ∀ p ∈ P, 2 < p) :
    (∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ P \ S, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ S, ((p : ℝ) - 2)) =
      ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  have h : (∏ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) - 2)) =
      ∏ p ∈ S, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_congr rfl
    intro p hp
    exact conductor_mass_identity (by exact_mod_cast hP p (hS hp))
  rw [h, mul_comm, Finset.prod_sdiff hS]

/-- Removing primes dividing N enlarges the ordinary survival product. -/
theorem survival_product_subset (P S : Finset ℕ) (hS : S ⊆ P)
    (hP : ∀ p ∈ P, 2 < p) :
    (∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
      ∏ p ∈ S, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  have hnon : ∀ p ∈ P, 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast hP p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
  have hle (T : Finset ℕ) (hT : T ⊆ P) :
      (∏ p ∈ T, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      have hmem := hT (Finset.mem_insert_self q T)
      have hp : (2 : ℝ) < q := by exact_mod_cast hP q hmem
      have hi := ih (fun p hp => hT (Finset.mem_insert_of_mem hp))
      rw [Finset.prod_insert hq]
      have hstep := mul_le_mul_of_nonneg_left hi (hnon q hmem)
      have hfrac : 0 ≤ (1 : ℝ) / ((q : ℝ) - 1) := by
        exact div_nonneg zero_le_one (by linarith)
      linarith
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 - (1 : ℝ) / ((p : ℝ) - 1)) hS]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun p hp => hnon p (hS hp))
    (hle _ Finset.sdiff_subset)

/-- Weighted contraction of the absolute remainder on removing a prime.
The costs of the two conductors can differ and are ordered. -/
theorem remove_prime_remainder {p A B cost largerCost : ℝ} (hp : 3 ≤ p)
    (hc : 0 ≤ cost) (hc' : cost ≤ largerCost) :
    |A - B| * cost * (1 - 1 / (p - 1)) ≤ |A| * cost + (p - 2) * |B| * largerCost := by
  have h₁ : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
  have h₂ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg (A - B)) hc)
    (by linarith : (1 : ℝ) - 1 / (p - 1) ≤ 1)
  have h₃ := mul_le_mul_of_nonneg_right (abs_sub A B) hc
  have h₄ := mul_le_mul_of_nonneg_left hc' (abs_nonneg B)
  have h₅ := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ p - 2 by linarith)
    (mul_nonneg (abs_nonneg B) (hc.trans hc'))
  linarith

/-- The printed block of 15 small odd primes has survival product above 0.1803. -/
theorem small_prime_product :
    (0.1803 : ℚ) < (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] : List ℚ).map
      (fun p => 1 - 1/(p-1))).prod := by norm_num [List.map_cons, List.prod_cons]

theorem small_odd_prime_list :
    (Finset.range 59).filter (fun q => Nat.Prime q ∧ 3 ≤ q) =
      {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53} := by decide

private theorem exp_nat_lower_fraction (n : ℕ) {t a : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ Real.exp t) :
    (2.7182818283 : ℝ) ^ n * a ≤ Real.exp ((n : ℝ) + t) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283)
    Real.exp_one_gt_d9.le n
  rw [Real.exp_add, ← mul_one (n : ℝ), Real.exp_nat_mul]
  exact mul_le_mul h hat ha (by positivity)

private theorem exp_nat_upper_fraction (n : ℕ) {t : ℝ} (ht : t < 1) :
    Real.exp ((n : ℝ) + t) ≤ (2.7182818286 : ℝ) ^ n / (1 - t) := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg, ← one_div] at h
  have ht' : Real.exp t ≤ 1 / (1 - t) := by
    apply (le_div_iff₀ (sub_pos.mpr ht)).2
    have hh := (le_div_iff₀ (Real.exp_pos t)).1 h
    linarith [show (-t + 1) * Real.exp t = Real.exp t * (1 - t) by ring]
  rw [Real.exp_add, ← mul_one (n : ℝ), Real.exp_nat_mul, div_eq_mul_inv]
  rw [one_div] at ht'
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n) ht'
    (Real.exp_pos _).le (by positivity)

theorem first_cell_cutoff : 53 < Real.exp (65 / 16) ∧ Real.exp (65 / 16) < 59 := by
  have hl := exp_nat_lower_fraction 4 (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ Real.exp (1 / 16) by
      have := Real.add_one_le_exp (1 / 16); linarith)
  have hu := exp_nat_upper_fraction 4 (by norm_num : (1 / 16 : ℝ) < 1)
  norm_num at hl hu ⊢
  constructor <;> linarith

def firstCellSievePrimes (N : ℕ) : Finset ℕ :=
  ((Finset.range 59).filter (fun p => Nat.Prime p ∧ 3 ≤ p)).filter (fun p => ¬p ∣ N)

theorem mem_firstCellSievePrimes {N p : ℕ} :
    p ∈ firstCellSievePrimes N ↔
      Nat.Prime p ∧ 3 ≤ p ∧ (p : ℝ) ≤ Real.exp (65 / 16) ∧ ¬p ∣ N := by
  constructor
  · intro hp
    obtain ⟨hprime, hN⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpr, h3⟩ := Finset.mem_filter.mp hprime
    refine ⟨hpr, h3, ?_, hN⟩
    rw [small_odd_prime_list] at hprime
    simp only [Finset.mem_insert, Finset.mem_singleton] at hprime
    rcases hprime with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;>
      norm_num <;> linarith [first_cell_cutoff.1]
  · rintro ⟨hpr, h3, hsize, hN⟩
    have hp : p < 59 := by exact_mod_cast hsize.trans_lt first_cell_cutoff.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hpr, h3⟩, hN⟩

/-- Lower bound for the manuscript's actual first-cell V_N(z), including
the dependence on any primes dividing N. -/
theorem first_cell_survival_lower_bound (N : ℕ) :
    (0.1803 : ℝ) < ∏ p ∈ firstCellSievePrimes N, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  have hP : ∀ p ∈ (Finset.range 59).filter (fun q => Nat.Prime q ∧ 3 ≤ q), 2 < p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have h := survival_product_subset _ (firstCellSievePrimes N) (Finset.filter_subset ..) hP
  rw [small_odd_prime_list] at h
  apply lt_of_lt_of_le _ h
  norm_num [Finset.prod_insert]

/-- The rational exponential enclosure used for the normalized lower term. -/
theorem exp_negative_half_bound : Real.exp ((-42.83 : ℝ) / 2) < 0.000000000502 := by
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.415) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have h := exp_nat_lower_fraction 21 (by positivity) ht
  norm_num at h
  rw [show ((-42.83 : ℝ) / 2) = -21.415 by norm_num, Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith

private theorem sum_log_eq_log_prod (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x) :
    (xs.map Real.log).sum = Real.log xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx' := hx x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hx y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih hxs,
      Real.log_mul hx'.ne' (List.prod_pos hxs).ne']

/-- The logarithmic mass of the exact list, with sufficient precision to
prove the printed ordinary lower main term. -/
theorem small_prime_log_sum :
    (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] : List ℝ).map Real.log).sum
      < 44.25 := by
  rw [sum_log_eq_log_prod _ (by intro x hx; simp at hx; rcases hx with
    h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> norm_num)]
  apply (Real.log_lt_iff_lt_exp (by norm_num [List.prod_cons])).2
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.25) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have h := exp_nat_lower_fraction 44 (by positivity) ht
  norm_num at h
  norm_num [List.prod_cons]
  linarith

/-- Lower term after the explicit-formula inequality of Section 2.1. -/
theorem lower_main_term :
    (0.99944 : ℝ) < 1 - 6 * Real.exp ((-42.83 : ℝ) / 2) *
      (2 ^ 15 * (-1 / 16 + 0.00001 + (25 / 193) *
        (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] : List ℝ).map Real.log).sum) + 0.61) := by
  have hs := small_prime_log_sum
  have he := exp_negative_half_bound
  have hprod := mul_le_mul_of_nonneg_left
    (show 2 ^ 15 * (-1 / 16 + 0.00001 + (25 / 193) *
      (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] : List ℝ).map Real.log).sum) + 0.61 ≤
      2 ^ 15 * (-1 / 16 + 0.00001 + (25 / 193) * 44.25) + 0.61 by linarith)
    (show 0 ≤ 6 * Real.exp ((-42.83 : ℝ) / 2) by positivity)
  linarith

/-- Sampling endpoints, proper powers, the unit and the restored chains. -/
theorem remaining_ordinary_costs (v : ℝ) (hv : 0.1803 ≤ v) :
    6 * Real.exp ((-42.83 : ℝ) / 2) / v * (43 / 2) +
        6 * Real.exp (-42.83) / v * (43 / 4 + 16 * 43 * Real.exp (243 / 16)) <
      0.0000004 := by
  have h₁ := exp_negative_half_bound
  have h₂ : Real.exp (-42.83) < (0.000000000502 : ℝ) ^ 2 := by
    rw [show (-42.83 : ℝ) = (-42.83 / 2) + (-42.83 / 2) by norm_num, Real.exp_add]
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 0.000000000502 + Real.exp (-42.83 / 2)
      by positivity)]
  have hy : Real.exp (243 / 16) < 4400000 := by
    have h := exp_nat_upper_fraction 15 (by norm_num : (3 / 16 : ℝ) < 1)
    norm_num at h ⊢
    linarith
  have hcost := mul_le_mul h₂.le
    (show 43 / 4 + 16 * 43 * Real.exp (243 / 16) ≤ (43 / 4 + 16 * 43 * 4400000 : ℝ)
      by linarith) (by positivity) (by positivity)
  field_simp [show 0 < v by linarith]
  linarith

/-- First-power rows, with both endpoint corrections, weighted by one half. -/
theorem first_power_rows :
    (0.2377666 + 0.2231419 + 0.1685666 + 0.1972488 + 0.0628002 + 0.0617422 +
     0.0915072 + 0.0913098 + 0.0614721 + 0.0625158 + 0.0316416 + 0.0642538 +
     0.1002641 + 0.1736711 - 0.01754702 + 0.00223075 : ℝ) / 2 < 0.80630 := by norm_num

/-- Square rows with both endpoint corrections, before sampling costs. -/
theorem square_rows :
    (0.0027913 + 0.0014211 + 0.0006528 + 0.0004511 + 0.0001570 + 0.0002810 +
      0.0004175 + 0.0000070 - 0.00031979 + 0.00000001 : ℝ) < 0.00586 := by norm_num

/-- Assembly of the ordinary lower bound from its separate analytic estimates.
The first-power input already includes the factor one half. -/
theorem ordinary_budget {score base firstPower squares sampling chains refund : ℝ}
    (hscore : base - firstPower - squares / 2 - sampling - chains + refund / 2 ≤ score)
    (hbase : 0.99944 ≤ base) (hfirst : firstPower ≤ 0.80630)
    (hsquares : squares ≤ 0.00586) (hsampling : sampling ≤ 0.000016)
    (hchains : chains ≤ 0.0000004) : 0.19019 + refund / 2 < score := by
  linarith

end ChenSections.LowerOrdinary
