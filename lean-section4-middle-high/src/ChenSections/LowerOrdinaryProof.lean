import ChenSections.LowerArithmetic
import ChenSections.LowerOrdinary
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.GCD.BigOperators

/-! Passage from the actual quadratic von Mangoldt sieve to the ordinary
prime score of Section 2. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic LowerCounting
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

def mangoldtWeight (N n : ℕ) : ℝ :=
  Λ n * ((n : ℝ) / N) * (1 - (n : ℝ) / N)

def rawSurvivors (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => n.Coprime N ∧
    ∀ p ∈ (N-n).primeFactors, p ≠ 2 → ordinaryCutoff < (p : ℝ)

def mangoldtScore (N : ℕ) : ℝ :=
  ∑ n ∈ rawSurvivors N, mangoldtWeight N n * coefficient (N-n) mediumCutoff

theorem mangoldtWeight_nonneg {n N : ℕ} (hn : n < N) : 0 ≤ mangoldtWeight N n := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hq : (n : ℝ) / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hn.le)
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    (sub_nonneg.mpr hq)

theorem mangoldtWeight_le_quarter (n N : ℕ) : mangoldtWeight N n ≤ Λ n / 4 := by
  unfold mangoldtWeight
  have h : ((n : ℝ)/N)*(1-(n : ℝ)/N) ≤ 1/4 := by
    nlinarith [sq_nonneg ((n : ℝ)/N - 1/2)]
  convert mul_le_mul_of_nonneg_left h (@ArithmeticFunction.vonMangoldt_nonneg n) using 1 <;> ring

theorem coefficient_le_one (m : ℕ) (y : ℝ) : coefficient m y ≤ 1 := by
  unfold coefficient
  have h₁ := Nat.cast_nonneg (α := ℝ) (mediumPrimes m y).card
  have h₂ := Nat.cast_nonneg (α := ℝ) ((mediumPrimes m y).filter (fun q => q*q ∣ m)).card
  have h₃ := Nat.cast_nonneg (α := ℝ) ((largePrimes m y).filter (fun q => q*q ∣ m)).card
  linarith

theorem weight_coefficient_le {n N : ℕ} (hn : n < N) :
    mangoldtWeight N n * coefficient (N-n) mediumCutoff ≤ Λ n / 4 :=
  (mul_le_of_le_one_right (mangoldtWeight_nonneg hn) (coefficient_le_one _ _)).trans
    (mangoldtWeight_le_quarter n N)

/-- One removed prime-power chain costs at most log(N)/4, regardless of its
intersection with the other sieve conditions. -/
theorem prime_chain_bound (S : Finset ℕ) {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hS : ∀ n ∈ S, ∃ k : ℕ, n = p^k ∧ n ≤ N) :
    (∑ n ∈ S, mangoldtWeight N n) ≤ Real.log (N : ℝ) / 4 := by
  have hs : S ⊆ (p ^ Nat.log p N).divisors := by
    intro n hn
    obtain ⟨k, rfl, hle⟩ := hS n hn
    exact Nat.mem_divisors.mpr
      ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hle), pow_ne_zero _ hp.ne_zero⟩
  have hsum : (∑ n ∈ S, Λ n) ≤ Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hlog := Real.log_le_log (show (0 : ℝ) < ((p^Nat.log p N : ℕ) : ℝ) by
    exact_mod_cast pow_pos hp.pos _) (show ((p^Nat.log p N : ℕ) : ℝ) ≤ N by
    exact_mod_cast Nat.pow_log_le_self p hN)
  calc
    _ ≤ ∑ n ∈ S, Λ n / 4 := Finset.sum_le_sum fun n _ => mangoldtWeight_le_quarter n N
    _ = (∑ n ∈ S, Λ n)/4 := (Finset.sum_div _ _ _).symm
    _ ≤ Real.log (N : ℝ)/4 := by linarith

def properPowers (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => IsPrimePow n ∧ ¬n.Prime

private theorem properPower_root {n N : ℕ} (hn : n ∈ properPowers N) :
    ∃ p ∈ Finset.Icc 1 N.sqrt, p.Prime ∧ ∃ k : ℕ, n = p^k := by
  obtain ⟨hlt, hpower, hnonprime⟩ := Finset.mem_filter.mp hn
  have hnN := Finset.mem_range.mp hlt
  obtain ⟨p,k,hp,hk,heq⟩ := (isPrimePow_nat_iff n).mp hpower
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hk₁ : k = 1 := by omega
    subst k
    simp at heq
    exact hnonprime (heq ▸ hp)
  have hsq : p^2 ≤ N := (Nat.pow_le_pow_right hp.pos hk₂).trans (heq ▸ hnN.le)
  refine ⟨p, Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_sqrt.mpr ?_⟩, hp, k, heq.symm⟩
  simpa [pow_two] using hsq

/-- The total cost of all proper prime powers is bounded without enumerating
their exponents. Each chain embeds in the divisors of its largest power. -/
theorem proper_powers_cost {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ properPowers N, mangoldtWeight N n) ≤ (N.sqrt : ℝ) * (Real.log N / 4) := by
  classical
  let roots := (Finset.Icc 1 N.sqrt).filter Nat.Prime
  have hpoint (n : ℕ) (hn : n ∈ properPowers N) :
      mangoldtWeight N n ≤ ∑ p ∈ roots, if ∃ k : ℕ, n = p^k then mangoldtWeight N n else 0 := by
    obtain ⟨p,hp,hprime,hk⟩ := properPower_root hn
    have hnon := mangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    have h := Finset.single_le_sum (f := fun p : ℕ => if ∃ k : ℕ, n = p^k then mangoldtWeight N n else 0)
      (s := roots) (by intro q _; split <;> positivity) (Finset.mem_filter.mpr ⟨hp,hprime⟩)
    simpa only [ite_eq_left hk] using h
  have hchain (p : ℕ) (hp : p ∈ roots) :
      (∑ n ∈ properPowers N, if ∃ k : ℕ, n = p^k then mangoldtWeight N n else 0) ≤ Real.log N / 4 := by
    rw [← Finset.sum_filter]
    apply prime_chain_bound _ (Finset.mem_filter.mp hp).2 hN.ne'
    intro n hn
    obtain ⟨hmem, k, hk⟩ := Finset.mem_filter.mp hn
    exact ⟨k,hk,(Finset.mem_range.mp (Finset.mem_filter.mp hmem).1).le⟩
  have hcard : (roots.card : ℝ) ≤ N.sqrt := by
    exact_mod_cast (show roots.card ≤ N.sqrt by
      simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 N.sqrt)))
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ _ := Finset.sum_le_sum hpoint
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _p ∈ roots, Real.log (N : ℝ) / 4 := Finset.sum_le_sum hchain
    _ = (roots.card : ℝ) * (Real.log N / 4) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

theorem rawSurvivors_prime_filter (N : ℕ) :
    (rawSurvivors N).filter (fun n => n.Prime ∧ 2 ≤ N - n) = survivingPrimes N := by
  ext n
  simp only [rawSurvivors, survivingPrimes, Finset.mem_filter]
  tauto

/-- Removing the proper powers and the single unit complement from the
actual prime-power weighted score costs at most the stated two losses. -/
theorem mangoldtScore_le_primeScore_add_costs {N : ℕ} (hN : 0 < N) (he : Even N) :
    mangoldtScore N ≤ ordinaryPrimeScore N + (N.sqrt : ℝ) * (Real.log N / 4) + Real.log N / 4 := by
  classical
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hpoint (n : ℕ) (hn : n ∈ rawSurvivors N) :
      mangoldtWeight N n * coefficient (N-n) mediumCutoff ≤
        (if n.Prime ∧ 2 ≤ N-n then primeWeight N n * coefficient (N-n) mediumCutoff else 0) +
        (if IsPrimePow n ∧ ¬n.Prime then mangoldtWeight N n else 0) +
        (if n = N-1 then Real.log (N : ℝ)/4 else 0) := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hunit : 0 ≤ (if n = N-1 then Real.log (N : ℝ)/4 else 0) := by split <;> positivity
    by_cases hp : n.Prime
    · have heq : mangoldtWeight N n = primeWeight N n := by
        simp [mangoldtWeight, primeWeight, ArithmeticFunction.vonMangoldt_apply_prime hp]
      by_cases hm : 2 ≤ N-n
      · simp [hp, hm, heq]
        linarith
      · have hone : n = N-1 := by omega
        have hpn := Real.log_le_log
          (show 0 < (n : ℝ) by exact_mod_cast hp.pos) (show (n : ℝ) ≤ N by exact_mod_cast hlt.le)
        have hbound := weight_coefficient_le hlt
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hbound
        rw [ite_eq_right (fun h => hm h.2), ite_eq_right (fun h => h.2 hp), ite_eq_left hone]
        simp only [zero_add]
        linarith
    · by_cases hpp : IsPrimePow n
      · have hle := mul_le_of_le_one_right (mangoldtWeight_nonneg hlt)
          (coefficient_le_one (N-n) mediumCutoff)
        simp [hp, hpp]
        linarith
      · have hzero := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simpa [mangoldtWeight, hp, hpp, hzero] using hunit
  have hproper : (∑ n ∈ rawSurvivors N,
      if IsPrimePow n ∧ ¬n.Prime then mangoldtWeight N n else 0) ≤
        (N.sqrt : ℝ) * (Real.log N / 4) := by
    rw [← Finset.sum_filter]
    apply le_trans _ (proper_powers_cost hN)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hmem, hpow⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1, hpow⟩
    · intro n hn _
      exact mangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hunit : (∑ n ∈ rawSurvivors N, if n = N-1 then Real.log (N : ℝ)/4 else 0) ≤
      Real.log (N : ℝ)/4 := by
    simp only [Finset.sum_ite_eq']
    split <;> linarith
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hsum
  rw [← Finset.sum_filter, rawSurvivors_prime_filter, ← ordinaryPrimeScore_eq_sum N he] at hsum
  unfold mangoldtScore
  linarith

theorem mem_rawSurvivors_iff (N n : ℕ) (hn : n < N) :
    n ∈ rawSurvivors N ↔ n.Coprime N ∧
      ∀ p ∈ LowerOrdinary.firstCellSievePrimes N, ¬p ∣ N-n := by
  classical
  simp only [rawSurvivors, Finset.mem_filter, Finset.mem_range, hn, true_and]
  constructor
  · rintro ⟨hcop, hsift⟩
    refine ⟨hcop, ?_⟩
    intro p hp hd
    obtain ⟨hpr,h3,hmax,_⟩ := LowerOrdinary.mem_firstCellSievePrimes.mp hp
    have hmem := Nat.mem_primeFactors.mpr ⟨hpr, hd, (Nat.sub_pos_of_lt hn).ne'⟩
    exact (not_lt_of_ge hmax) (hsift p hmem (by omega))
  · rintro ⟨hcop, hsift⟩
    refine ⟨hcop, ?_⟩
    intro p hp hne
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hmax
    have hN : ¬p ∣ N := by
      intro hdN
      have hdn : p ∣ n := by simpa only [Nat.sub_sub_self hn.le] using Nat.dvd_sub hdN hd
      have h := Nat.dvd_gcd hdn hdN
      rw [hcop.gcd_eq_one] at h
      exact hpr.not_dvd_one h
    exact hsift p (LowerOrdinary.mem_firstCellSievePrimes.mpr
        ⟨hpr, by have := hpr.two_le; omega, hmax, hN⟩) hd

/-- Pointwise finite inclusion--exclusion, with half-open intervals handled
upstream by the explicit list of sieve primes. -/
theorem sieve_indicator (P : Finset ℕ) (m : ℕ) :
    (if ∀ p ∈ P, ¬p ∣ m then (1 : ℝ) else 0) =
      ∑ S ∈ P.powerset, if ∀ p ∈ S, p ∣ m then (-1 : ℝ)^S.card else 0 := by
  classical
  let factors := P.filter fun p => p ∣ m
  have hset : P.powerset.filter (fun S => ∀ p ∈ S, p ∣ m) = factors.powerset := by
    ext S
    simp only [factors, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub,hd⟩ p hp
      exact Finset.mem_filter.mpr ⟨hsub hp,hd p hp⟩
    · intro hsub
      exact ⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1,
             fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
  have hbin := Finset.sum_pow_mul_eq_add_pow (-1 : ℝ) 1 factors
  rw [← Finset.sum_filter, hset]
  simp only [one_pow, mul_one, neg_add_cancel] at hbin
  rw [hbin]
  by_cases h : ∀ p ∈ P, ¬p ∣ m
  · have he : factors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp =>
      h p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    rw [ite_eq_left h, he]
    simp
  · have h' := h
    push Not at h'
    obtain ⟨p,hp,hd⟩ := h'
    have hpos : 0 < factors.card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,hd⟩⟩
    simp [h,zero_pow hpos.ne']

theorem distinct_prime_product_dvd (P : Finset ℕ) (m : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, p) ∣ m ↔ ∀ p ∈ P, p ∣ m := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hprime := hP q (Finset.mem_insert_self q P)
    have hp : ∀ p ∈ P, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hc : q.Coprime (∏ p ∈ P, p) := Nat.coprime_prod_right_iff.mpr (fun p hmem =>
      (Nat.coprime_primes hprime (hp p hmem)).2 (by rintro rfl; exact hq hmem))
    rw [Finset.prod_insert hq, Finset.forall_mem_insert, ← ih hp]
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · exact fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2

/-- Progression in the full coprime quadratic Mangoldt sequence N−n. -/
def modularProgression (N modulus : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => n.Coprime N),
    if modulus ∣ N-n then mangoldtWeight N n else 0

def siftedProgression (N d : ℕ) : ℝ :=
  ∑ n ∈ rawSurvivors N, if d ∣ N-n then mangoldtWeight N n else 0

private theorem raw_complement_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ (rawSurvivors N).image (N-·), f (N-m) m) =
      ∑ n ∈ rawSurvivors N, f n (N-n) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.sub_sub_self (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le]
  · intro a ha b hb heq
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    change N-a = N-b at heq
    omega

theorem mangoldtScore_eq_progressions (N : ℕ) (he : Even N) :
    mangoldtScore N = siftedProgression N 1 -
      (∑ q ∈ sievePrimes N ordinaryCutoff (fun q => (q : ℝ) ≤ mediumCutoff),
        (siftedProgression N q + siftedProgression N (q*q))) / 2 -
      ∑ q ∈ sievePrimes N ordinaryCutoff (fun q => ¬(q : ℝ) ≤ mediumCutoff),
        siftedProgression N (q*q) := by
  let M := (rawSurvivors N).image (N-·)
  have hpos (m : ℕ) (hm : m ∈ M) : 0 < m := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    exact Nat.sub_pos_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hbound (m : ℕ) (hm : m ∈ M) : m ≤ N := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    exact Nat.sub_le N n
  have hsift (m : ℕ) (hm : m ∈ M) : ∀ p ∈ m.primeFactors, ordinaryCutoff < (p : ℝ) := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hlt,hcop,hs⟩ := Finset.mem_filter.mp hn
    exact survivor_prime_factors he (Finset.mem_range.mp hlt).le hcop hs
  have hprogress (d : ℕ) : divisibilityWeight M (fun m => mangoldtWeight N (N-m)) d =
      siftedProgression N d := raw_complement_sum N
        (fun n m => if d ∣ m then mangoldtWeight N n else 0)
  have h := ordinary_score_identity M (fun m => mangoldtWeight N (N-m)) hpos hbound hsift
      (y := mediumCutoff)
  simpa only [hprogress, M, raw_complement_sum N (fun n m =>
    mangoldtWeight N n * coefficient m mediumCutoff), mangoldtScore] using h

/-- The actual ordinary progression is a signed sum at moduli d times a
squarefree product of the small primes, including all n sharing a prime
factor with the complementary modulus as specified by the coprimality mask. -/
theorem actual_progression_inclusion_exclusion (N d : ℕ)
    (hd : ∀ p ∈ LowerOrdinary.firstCellSievePrimes N, d.Coprime p) :
    siftedProgression N d =
      ∑ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset,
        (-1 : ℝ)^S.card * modularProgression N (d * ∏ p ∈ S, p) := by
  classical
  let P := LowerOrdinary.firstCellSievePrimes N
  have hraw : rawSurvivors N = ((Finset.range N).filter (fun n => n.Coprime N)).filter
      (fun n => ∀ p ∈ P, ¬p ∣ N-n) := by
    ext n
    by_cases hlt : n < N
    · rw [mem_rawSurvivors_iff N n hlt]
      simp [P, hlt]
    · simp [rawSurvivors, hlt]
  unfold siftedProgression modularProgression
  rw [hraw, Finset.sum_filter]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hleft : (if ∀ p ∈ P, ¬p ∣ N-n then
        (if d ∣ N-n then mangoldtWeight N n else 0) else 0) =
        (if ∀ p ∈ P, ¬p ∣ N-n then (1 : ℝ) else 0) *
        (if d ∣ N-n then mangoldtWeight N n else 0) := by
    split <;> simp
  rw [hleft, sieve_indicator, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have hsub : S ⊆ P := Finset.mem_powerset.mp hS
  have hc : d.Coprime (∏ p ∈ S, p) := Nat.coprime_prod_right_iff.mpr (fun p hp => hd p (hsub hp))
  have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    (LowerOrdinary.mem_firstCellSievePrimes.mp (hsub hp)).1
  have hmod : d * (∏ p ∈ S, p) ∣ N-n ↔ d ∣ N-n ∧ ∀ p ∈ S, p ∣ N-n := by
    rw [← distinct_prime_product_dvd S (N-n) hpr]
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h₁ : d ∣ N-n <;> by_cases h₂ : ∀ p ∈ S, p ∣ N-n <;> simp [hmod,h₁,h₂]

end
end ChenSections.LowerOrdinaryProof
