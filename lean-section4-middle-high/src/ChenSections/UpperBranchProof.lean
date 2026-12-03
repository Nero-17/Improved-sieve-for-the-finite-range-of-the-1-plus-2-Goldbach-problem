import ChenSections.UpperSupport
import ChenSections.UpperErrorProof

/-! Finite divisor-column identities and transfers for the upper range.
The ordinary data consist of the actual primes p<N coprime to N. -/
namespace ChenSections.UpperBranchProof
open Finset Real UpperSupport UpperErrorProof
open scoped Classical

/-- The actual sieving set; all the complements considered here have
magnitude below N, while the two cutoffs are strictly below N. -/
noncomputable def sievePrimes (N : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter fun p => p.Prime ∧ (p:ℝ) < x ∧ ¬ p ∣ N

def survives (P : Finset ℕ) (m : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ m

/-- Raw count of a congruence column for a general finite sequence. -/
noncomputable def column {α : Type*} (A : Finset α) (test : α → ℕ → Prop) (d : ℕ) : ℝ := by
  classical exact Nat.cast ((A.filter (fun m => test m d)).card)

/-- Pointwise sieve coefficients, summed only over the active divisors. -/
noncomputable def divisorWeight (D : Finset ℕ) (w : ℕ → ℝ) (test : ℕ → Prop) : ℝ := by
  classical exact ∑ d ∈ D, if test d then w d else 0

theorem sum_of_divisor_columns {α : Type*} (A : Finset α) (test : α → ℕ → Prop)
    (D : Finset ℕ) (w : ℕ → ℝ) :
    ∑ m ∈ A, divisorWeight D w (test m) = ∑ d ∈ D, w d * column A test d := by
  classical
  unfold divisorWeight column
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul,mul_comm]

theorem ordinary_survivor_criterion {N p : ℕ} (hp : p ∈ ordinaryPrimes N) (x : ℝ) :
    N-p ∈ ordinarySurvivors N x ↔ survives (sievePrimes N x) (N-p) := by
  classical
  obtain ⟨hpN,hp',hcop⟩ := Finset.mem_filter.mp hp
  have hpLt := Finset.mem_range.mp hpN
  have hm : 0 < N-p := Nat.sub_pos_of_lt hpLt
  have hmLt : N-p < N := by have := hp'.pos; omega
  rw [mem_ordinarySurvivors]
  have hsub : N-(N-p) = p := Nat.sub_sub_self hpLt.le
  rw [hsub]
  have hnot := hp'.coprime_iff_not_dvd.mp hcop
  simp only [hm,hmLt,hp',hnot,not_false_eq_true,true_and]
  constructor
  · intro h q hq hd
    obtain ⟨_,hprime,hlt,hnd⟩ := Finset.mem_filter.mp hq
    exact (not_lt_of_ge (h q (Nat.mem_primeFactors.mpr ⟨hprime,hd,hm.ne'⟩) hnd)) hlt
  · intro h q hq hnd
    by_contra! hlt
    have hdiv := Nat.dvd_of_mem_primeFactors hq
    have hqLt := lt_of_le_of_lt (Nat.le_of_dvd hm hdiv) hmLt
    exact h q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqLt,Nat.prime_of_mem_primeFactors hq,hlt,hnd⟩) hdiv

noncomputable def siftedProgression (N d : ℕ) (z : ℝ) : Finset ℕ := by
  classical exact (progressionPrimes N d).filter (fun p => survives (sievePrimes N z) (N-p))

/-- Equality with the original sifted complements, including their
divisibility by an auxiliary factor q. -/
theorem sifted_card (N q : ℕ) (z : ℝ) :
    (siftedProgression N q z).card =
      ((ordinarySurvivors N z).filter (fun m => q ∣ m)).card := by
  classical
  apply Finset.card_bij (fun p _ => N-p)
  · intro p hp
    obtain ⟨hprog,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hord,hq⟩ := Finset.mem_filter.mp hprog
    exact Finset.mem_filter.mpr ⟨(ordinary_survivor_criterion hord z).2 hs,hq⟩
  · intro p hp p' hp' h
    have hl (u) (hu : u ∈ siftedProgression N q z) : u < N :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    have := hl _ hp; have := hl _ hp'; omega
  · intro m hm
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm0,hmN,hp,hnd,_⟩ := (mem_ordinarySurvivors N m z).1 hs
    have hback : N-(N-m) = m := Nat.sub_sub_self hmN.le
    have hord : N-m ∈ ordinaryPrimes N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp,hp.coprime_iff_not_dvd.mpr hnd⟩
    refine ⟨N-m,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hord,by rwa [hback]⟩,?_⟩,hback⟩
    exact (ordinary_survivor_criterion hord z).1 (by rwa [hback])

/-- If q divides N its upper ordinary subtraction is empty. -/
theorem progression_empty_of_prime_dvd {N q : ℕ} (hq : q.Prime) (hd : q ∣ N) :
    progressionPrimes N q = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ho,hm⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr,hp',hcop⟩ := Finset.mem_filter.mp ho
  have hpLt := Finset.mem_range.mp hr
  have hqp : q ∣ p := by
    rw [←Nat.sub_sub_self hpLt.le]
    exact Nat.dvd_sub hd hm
  have : q ∣ 1 := by simpa [Nat.Coprime.gcd_eq_one hcop] using Nat.dvd_gcd hqp hd
  exact hq.ne_one (Nat.dvd_one.mp this)

theorem ordinary_column (N q d : ℕ) (hcop : q.Coprime d) :
    column (progressionPrimes N q) (fun p m => m ∣ N-p) d =
      ((progressionPrimes N (q*d)).card : ℝ) := by
  classical
  unfold column progressionPrimes
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ))
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp,hq⟩,hd⟩
    exact ⟨hp,hcop.mul_dvd_of_dvd_of_dvd hq hd⟩
  · rintro ⟨hp,hprod⟩
    exact ⟨⟨hp,(dvd_mul_right q d).trans hprod⟩,(dvd_mul_left d q).trans hprod⟩

/-- Numerical error after applying signed weights to actual modulus
columns. No cancellation in the progression errors is used. -/
theorem centered_column_error (D : Finset ℕ) (w count center : ℕ → ℝ)
    (B : ℝ) (_hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (he : ∀ d ∈ D, |count d-center d| ≤ B) :
    |(∑ d ∈ D, w d*count d) - ∑ d ∈ D, w d*center d| ≤ D.card*B := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ D, |w d*count d-w d*center d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, B := Finset.sum_le_sum fun d hd => by
      rw [←mul_sub,abs_mul]
      exact (mul_le_mul (hw d hd) (he d hd) (abs_nonneg _) zero_le_one).trans (by simp)
    _ = _ := by simp [nsmul_eq_mul]

/-- The density of a modulus qd factors for the outer medium prime and
its coprime inner sieve modulus. -/
theorem density_column (q d : ℕ) (h : q.Coprime d) (size : ℝ) :
    size/(Nat.totient (q*d):ℝ) = size/(Nat.totient q:ℝ)/(Nat.totient d:ℝ) := by
  rw [Nat.totient_mul h,Nat.cast_mul]
  ring


/-- The modulus q*d retains q as its unique prime divisor at least z.
This is used to charge one progression error per final modulus. -/
theorem large_prime_unique {q₁ q₂ d₁ d₂ : ℕ} {z : ℝ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hz : z ≤ (q₁:ℝ))
    (hsmall : ∀ p, p.Prime → p ∣ d₂ → (p:ℝ) < z)
    (h : q₁*d₁ = q₂*d₂) : q₁ = q₂ ∧ d₁ = d₂ := by
  have hd : q₁ ∣ q₂*d₂ := h ▸ dvd_mul_right q₁ d₁
  obtain hq | hd₂ := hq₁.dvd_mul.mp hd
  · have he := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hq
    subst q₂
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hq₁.pos h⟩
  · exact ((not_lt_of_ge hz) (hsmall _ hq₁ hd₂)).elim

theorem count_distinct_outer_moduli (Q : Finset ℕ) (D : ℕ → Finset ℕ)
    (H : ℕ) (z : ℝ) (hq : ∀ q ∈ Q, q.Prime ∧ z ≤ (q:ℝ))
    (hs : ∀ q ∈ Q, ∀ d ∈ D q, ∀ p, p.Prime → p ∣ d → (p:ℝ) < z)
    (hr : ∀ q ∈ Q, ∀ d ∈ D q, 1 ≤ q*d ∧ q*d ≤ H) :
    (∑ q ∈ Q, (D q).card) ≤ H := by
  classical
  rw [← Finset.card_sigma]
  let S := Q.sigma D
  have himg : Set.MapsTo (fun v : (q : ℕ) × ℕ => v.1*v.2) (↑S) (↑(Icc 1 H)) := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp hv
    exact Finset.mem_Icc.mpr (hr _ h₁ _ h₂)
  have hinj : Set.InjOn (fun v : (q : ℕ) × ℕ => v.1*v.2) (↑S) := by
    rintro ⟨q,d⟩ hv ⟨p,k⟩ hw heq
    obtain ⟨hq',hd⟩ := Finset.mem_sigma.mp hv
    obtain ⟨hp',hk⟩ := Finset.mem_sigma.mp hw
    obtain ⟨rfl,rfl⟩ := large_prime_unique (hq q hq').1 (hq p hp').1 (hq q hq').2
      (hs p hp' k hk) heq
    rfl
  simpa [S,Nat.card_Icc] using Finset.card_le_card_of_injOn _ himg hinj

private theorem sum_keep (N q : ℕ) (z : ℝ) :
    (∑ p ∈ progressionPrimes N q, if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) =
    (siftedProgression N q z).card := by
  classical
  rw [← Finset.sum_filter]
  simp [siftedProgression]

/-- Pointwise signed divisibility weights commute with counting actual primes. -/
theorem ordinary_modulus_expansion (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) :
    ∑ p ∈ progressionPrimes N q, divisorWeight D w (fun d => d ∣ N-p) =
      ∑ d ∈ D, w d * ((progressionPrimes N (q*d)).card:ℝ) := by
  rw [sum_of_divisor_columns]
  exact Finset.sum_congr rfl fun d hd => by rw [ordinary_column N q d (hcop d hd)]

private theorem ordinary_center_sum (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) :
    (∑ d ∈ D, w d * (((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ))) =
      ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d:ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [density_column q d (hcop d hd)]
  ring

theorem ordinary_expansion_error (N q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((progressionPrimes N (q*d)).card:ℝ) -
        ((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ)| ≤ B) :
    |(∑ p ∈ progressionPrimes N q, divisorWeight D w (fun d => d ∣ N-p)) -
      ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
        (∑ d ∈ D, w d / (Nat.totient d:ℝ))| ≤ D.card*B := by
  rw [ordinary_modulus_expansion _ _ _ _ hcop, ← ordinary_center_sum _ _ _ _ hcop]
  exact centered_column_error _ _ _ _ _ hb hw hap

/-- Finite lower and upper sieve comparisons: each branch is charged for
only the distinct supported moduli; the center is the original sequence. -/
theorem ordinary_sieve_lower (N q : ℕ) (z : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((progressionPrimes N (q*d)).card:ℝ) -
        ((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ)| ≤ B)
    (hpoint : ∀ p ∈ progressionPrimes N q, divisorWeight D w (fun d => d ∣ N-p) ≤
        if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) :
    ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
      (∑ d ∈ D, w d / (Nat.totient d:ℝ)) - D.card*B ≤
      (siftedProgression N q z).card := by
  have he := (abs_le.mp (ordinary_expansion_error N q D w B hcop hb hw hap)).1
  have hs := Finset.sum_le_sum hpoint
  rw [sum_keep] at hs
  linarith

theorem ordinary_sieve_upper (N q : ℕ) (z : ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hcop : ∀ d ∈ D, q.Coprime d) (hb : 0 ≤ B) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hap : ∀ d ∈ D, |((progressionPrimes N (q*d)).card:ℝ) -
        ((ordinaryPrimes N).card:ℝ)/(Nat.totient (q*d):ℝ)| ≤ B)
    (hpoint : ∀ p ∈ progressionPrimes N q,
        (if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) ≤
        divisorWeight D w (fun d => d ∣ N-p)) :
    ((siftedProgression N q z).card:ℝ) ≤
    ((ordinaryPrimes N).card:ℝ)/(Nat.totient q:ℝ) *
      (∑ d ∈ D, w d / (Nat.totient d:ℝ)) + D.card*B := by
  have he := (abs_le.mp (ordinary_expansion_error N q D w B hcop hb hw hap)).2
  have hs := Finset.sum_le_sum hpoint
  rw [sum_keep] at hs
  linarith

end ChenSections.UpperBranchProof

