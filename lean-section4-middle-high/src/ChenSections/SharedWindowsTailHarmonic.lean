import ChenSections.SharedWindowsCoefficients
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Finite Euler products and harmonic weights for the switched modulus sums. -/
namespace ChenSections.TailHarmonic

open Finset Real
noncomputable section

def primeWeight (p : ℕ) : ℝ := 1/((p:ℝ)*((p:ℝ)-1))

private theorem primeWeight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeWeight p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))

private theorem consecutive_weight (a k : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Ico a (a+k), primeWeight n = 1/((a:ℝ)-1) - 1/((a:ℝ)+k-1) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih, primeWeight]
    push_cast
    have hk : 0 ≤ (k:ℝ) := by positivity
    have h₁ : (a:ℝ)+k-1 ≠ 0 := by linarith
    have h₂ : (a:ℝ)+k ≠ 0 := by linarith
    have h₃ : (a:ℝ)+ (k+1)-1 ≠ 0 := by linarith
    field_simp
    ring

private theorem finite_weight_le (s : Finset ℕ) {a : ℕ} (ha : 2 ≤ a)
    (hs : ∀ n ∈ s, a ≤ n) : ∑ n ∈ s, primeWeight n ≤ 1/((a:ℝ)-1) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [sum_empty]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    exact div_nonneg zero_le_one (by linarith)
  · let b := s.max' hne + 1
    have hsub : s ⊆ Ico a (a+b) := fun n hn => mem_Ico.mpr ⟨hs n hn, by
      have := s.le_max' n hn
      dsimp [b]; omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ =>
      primeWeight_nonneg (ha.trans (mem_Ico.mp hn).1))).trans ?_
    rw [consecutive_weight _ _ ha]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    have : 0 ≤ (b:ℝ) := by positivity
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

theorem finite_euler_product (s : Finset ℕ) {a : ℕ} (ha : 2 ≤ a)
    (hs : ∀ p ∈ s, a ≤ p) :
    ∏ p ∈ s, (1 + primeWeight p) ≤ Real.exp (1/((a:ℝ)-1)) := by
  calc
    _ ≤ ∏ p ∈ s, Real.exp (primeWeight p) := by
      exact Finset.prod_le_prod₀ (fun p h => by have := primeWeight_nonneg (ha.trans (hs p h)); positivity)
        (fun p _ => by linarith [Real.add_one_le_exp (primeWeight p)])
    _ = Real.exp (∑ p ∈ s, primeWeight p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (finite_weight_le s ha hs)

private theorem sqfree_totient {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  have h' : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    have h0 := Nat.pos_of_ne_zero hn.ne_zero
    exact Nat.eq_of_mul_eq_mul_right h0 (by simpa [mul_comm] using h)
  rw [h', Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp

private theorem sqfree_weight {n : ℕ} (hn : Squarefree n) :
    1/((n:ℝ)*n.totient) = ∏ p ∈ n.primeFactors, primeWeight p := by
  have hnum : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hn).symm
  rw [sqfree_totient hn, hnum, ← Finset.prod_mul_distrib]
  unfold primeWeight
  calc
    _ = (∏ _p ∈ n.primeFactors, (1:ℝ)) / ∏ p ∈ n.primeFactors, (p:ℝ)*((p:ℝ)-1) := by simp
    _ = _ := (Finset.prod_div_distrib (fun _ : ℕ => (1:ℝ)) (fun p : ℕ => (p:ℝ)*((p:ℝ)-1))).symm

/-- Every finite subfamily of squarefree integers satisfies the Euler-product
bound, with strict universal upper bound 3. -/
theorem squarefree_weight_lt_three (s : Finset ℕ) (hs : ∀ n ∈ s, Squarefree n) :
    (∑ n ∈ s, 1/((n:ℝ)*n.totient)) < 3 := by
  classical
  let primes := s.biUnion Nat.primeFactors
  have hp : ∀ p ∈ primes, p.Prime := by
    intro p h
    obtain ⟨n,_,hn⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors hn
  have ht : s.image Nat.primeFactors ⊆ primes.powerset := by
    intro t ht
    rcases mem_image.mp ht with ⟨n,hn,rfl⟩
    exact mem_powerset.mpr fun p h => mem_biUnion.mpr ⟨n,hn,h⟩
  calc
    _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, primeWeight p := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun n hn => sqfree_weight (hs n hn)
      · intro n hn m hm h
        simpa only [Nat.prod_primeFactors_of_squarefree (hs n hn),
          Nat.prod_primeFactors_of_squarefree (hs m hm)] using
          congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) h
    _ ≤ ∑ t ∈ primes.powerset, ∏ p ∈ t, primeWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg ht fun t h _ => Finset.prod_nonneg fun p h' =>
        primeWeight_nonneg (hp p (mem_powerset.mp h h')).two_le
    _ = ∏ p ∈ primes, (1+primeWeight p) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (1/((2:ℝ)-1)) := finite_euler_product primes (a := 2) (by decide)
      (fun p h => (hp p h).two_le)
    _ < 3 := by norm_num; linarith [Real.exp_one_lt_d9]

private theorem odd_harmonic {H : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, Odd n ∧ n ≤ H) :
    (∑ n ∈ s, 1/(n:ℝ)) ≤ 1 + (1 + Real.log H)/2 := by
  classical
  let t := s.erase 1
  have h₁ : (∑ n ∈ s, 1/(n:ℝ)) ≤ 1 + ∑ n ∈ t, 1/(n:ℝ) := by
    by_cases h : 1 ∈ s
    · rw [← Finset.sum_erase_add _ _ h]
      simp only [Nat.cast_one, div_one]
      dsimp [t]; linarith
    · simp [t, Finset.erase_eq_of_notMem h]
  have hodd (n : ℕ) (hn : n ∈ t) := (hs n (mem_erase.mp hn).2).1
  have hhalf (n : ℕ) (hn : n ∈ t) : 1 ≤ n/2 := by
    rcases hodd n hn with ⟨k,hk⟩
    have := (mem_erase.mp hn).1
    omega
  have hsub : t.image (fun n => n/2) ⊆ Icc 1 H := by
    intro j hj
    rcases mem_image.mp hj with ⟨n,hn,rfl⟩
    exact mem_Icc.mpr ⟨hhalf n hn, (Nat.div_le_self _ _).trans (hs n (mem_erase.mp hn).2).2⟩
  have hle : ∑ n ∈ t, 1/(n:ℝ) ≤ (∑ j ∈ Icc 1 H, 1/(j:ℝ))/2 := by
    calc
      _ ≤ ∑ n ∈ t, (1/((n/2 : ℕ) : ℝ))/2 := by
        apply sum_le_sum; intro n hn
        have hp : 0 < ((n/2 : ℕ) : ℝ) := by exact_mod_cast hhalf n hn
        have hpn : (0:ℝ) < n := by
          obtain ⟨k,hk⟩ := hodd n hn
          exact_mod_cast (by omega : 0 < n)
        have hmul : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
        rw [div_div]
        apply (div_le_div_iff₀ hpn (by positivity)).mpr
        linarith
      _ = (∑ j ∈ t.image (fun n : ℕ => (n/2:ℕ)), 1/(j:ℝ))/2 := by
        rw [sum_div, sum_image]
        intro a ha b hb he
        change a/2 = b/2 at he
        obtain ⟨i,hi⟩ := hodd a ha
        obtain ⟨j,hj⟩ := hodd b hb
        omega
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1/(n:ℝ))
          hsub (fun _ _ _ => by positivity)
  have hh := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [one_div] at hle h₁ ⊢
  linarith

private theorem odd_multiple_harmonic {H d : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Odd n ∧ n ≤ H ∧ d ∣ n) :
    ∑ n ∈ s, 1/(n:ℝ) ≤ (1 + (1 + Real.log H)/2) / d := by
  classical
  have hmul (n : ℕ) (hn : n ∈ s) : n/d*d=n := Nat.div_mul_cancel (hs n hn).2.2
  have h := odd_harmonic (s.image fun n => n/d) (H := H) (by
    intro j hj
    rcases mem_image.mp hj with ⟨n,hn,rfl⟩
    exact ⟨(hs n hn).1.of_dvd_nat ⟨d,(hmul n hn).symm⟩, (Nat.div_le_self _ _).trans (hs n hn).2.1⟩)
  have he : (∑ n ∈ s, 1/(n:ℝ)) =
      (∑ j ∈ s.image (fun n => n/d), 1/(j:ℝ))/d := by
    rw [sum_div, sum_image]
    · apply sum_congr rfl; intro n hn
      rw [div_div, ← Nat.cast_mul, hmul n hn]
    · intro a ha b hb hab
      change a/d = b/d at hab
      rw [← hmul a ha, ← hmul b hb, hab]
  rw [he]
  exact div_le_div_of_nonneg_right h (by positivity)

private def divisorWeight (p : ℕ) : ℝ := 1/((p:ℝ)-1)

private theorem divisor_expand {n : ℕ} (hn : Squarefree n) :
    1/(n.totient:ℝ) =
      (1/(n:ℝ)) * ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, divisorWeight p := by
  rw [← Finset.prod_one_add]
  have hnum : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hn).symm
  rw [sqfree_totient hn, hnum]
  simp only [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  unfold divisorWeight
  field_simp; ring

/-- At odd squarefree cofactors the elementary divisor expansion and the
odd harmonic series alone give the manuscript's factor 1.1. -/
theorem odd_reciprocal_totient {H : ℕ} (hH : 10 ≤ Real.log H) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Squarefree n ∧ Odd n ∧ n ≤ H) :
    (∑ n ∈ s, 1/(n.totient:ℝ)) ≤ 1.1 * Real.log H := by
  classical
  let primes := s.biUnion Nat.primeFactors
  have hp (p : ℕ) (h : p ∈ primes) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp h
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd := (hs n hn).2.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rcases hodd with ⟨k,hk⟩
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hsub (n : ℕ) (hn : n ∈ s) : n.primeFactors ⊆ primes :=
    fun p h => mem_biUnion.mpr ⟨n,hn,h⟩
  let Hodd := 1 + (1 + Real.log H)/2
  have hHodd : 0 ≤ Hodd := by dsimp [Hodd]; linarith
  calc
    _ = ∑ n ∈ s, ∑ t ∈ primes.powerset, if t ⊆ n.primeFactors then
        (∏ p ∈ t, divisorWeight p) * (1/(n:ℝ)) else 0 := by
      apply sum_congr rfl; intro n hn
      rw [divisor_expand (hs n hn).1, ← sum_filter]
      have hf : primes.powerset.filter (fun t => t ⊆ n.primeFactors) = n.primeFactors.powerset := by
        ext t
        simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        exact fun h => h.trans (hsub n hn)
      rw [hf, ← sum_mul, mul_comm]
    _ = ∑ t ∈ primes.powerset, (∏ p ∈ t, divisorWeight p) *
      (∑ n ∈ s.filter (fun n : ℕ => t ⊆ n.primeFactors), 1/(n:ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl; intro t ht
      rw [mul_sum, sum_filter]
    _ ≤ ∑ t ∈ primes.powerset, (∏ p ∈ t, divisorWeight p) * (Hodd/(∏ p ∈ t, p : ℕ)) := by
      apply sum_le_sum; intro t ht
      have hb := mem_powerset.mp ht
      apply mul_le_mul_of_nonneg_left
      · apply odd_multiple_harmonic (Finset.prod_pos fun p h => (hp p (hb h)).1.pos)
        intro n hn
        obtain ⟨hns,htn⟩ := mem_filter.mp hn
        exact ⟨(hs n hns).2.1, (hs n hns).2.2, (Finset.prod_dvd_prod_of_subset _ _ _ htn).trans
          n.prod_primeFactors_dvd⟩
      · exact Finset.prod_nonneg fun p h => by
          have hi : (3:ℝ) ≤ p := by exact_mod_cast (hp p (hb h)).2
          exact div_nonneg zero_le_one (by linarith)
    _ = Hodd * ∏ p ∈ primes, (1+primeWeight p) := by
      rw [prod_one_add, mul_sum]
      apply sum_congr rfl; intro t ht
      rw [Nat.cast_prod]
      have he : (∏ p ∈ t, divisorWeight p)/(∏ p ∈ t, (p:ℝ)) = ∏ p ∈ t, primeWeight p := by
        rw [← prod_div_distrib]
        apply prod_congr rfl; intro p hp
        unfold divisorWeight primeWeight
        rw [div_div, mul_comm]
      rw [← he]; ring
    _ ≤ Hodd * Real.exp (1/((3:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left (finite_euler_product primes (a := 3) (by decide)
        (fun p h => (hp p h).2)) hHodd
    _ ≤ _ := by
      have he : Real.exp (1/((3:ℝ)-1)) ≤ 1.65 := by
        have hj := Real.exp_bound' (x := (1/2:ℝ)) (by norm_num) (by norm_num) (n := 7) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hj ⊢
        linarith
      have hh := mul_le_mul_of_nonneg_left he hHodd
      dsimp [Hodd] at hh ⊢
      linarith

end
end ChenSections.TailHarmonic
