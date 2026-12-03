import ChenSections.UpperSupportProofProduct

namespace ChenSections.UpperSupportProof

noncomputable section

def smallPrimes : Finset ℕ := {3,5,7,11,13,17,19}

def realModulus (small large : Finset ℕ) : ℕ := (∏ p ∈ small, p) * ∏ p ∈ large, p

def primeLabelLeft (x : ℝ) (p : ℕ) : ℝ := Real.log x / reciprocalPrimeProduct p x

def primeLabelRight (x : ℝ) (p : ℕ) : ℝ := primeLabelLeft x p / UpperProduct.sieveFactor p

private theorem reciprocalFactor_one_le (r : ℕ) (hr : (2:ℝ) < r) :
    1 ≤ (UpperProduct.sieveFactor r)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (strict_factor_pos r hr)).2
  unfold UpperProduct.sieveFactor
  have : 0 ≤ 1/((r:ℝ)-1) := one_div_nonneg.mpr (by linarith)
  linarith

private theorem right_endpoint_formula (x : ℝ) (p : ℕ) (hp : p.Prime)
    (h2 : (2:ℝ) < p) (hpx : (p:ℝ) < x) :
    primeLabelRight x p = Real.log x /
      (∏ r ∈ (primeInterval p x).erase p, (UpperProduct.sieveFactor r)⁻¹) := by
  have hpin : p ∈ primeInterval p x := mem_primeInterval.mpr ⟨hp,le_rfl,hpx⟩
  unfold primeLabelRight primeLabelLeft reciprocalPrimeProduct
  rw [← Finset.prod_erase_mul _ _ hpin]
  have hs := (strict_factor_pos p h2).ne'
  field_simp

theorem ordered_prime_labels (x : ℝ) (p q : ℕ) (hp : p.Prime)
    (h2 : (2:ℝ) < p) (hpq : p < q) (hqx : (q:ℝ) < x) :
    primeLabelRight x p ≤ primeLabelLeft x q := by
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  rw [right_endpoint_formula x p hp h2 (hpq'.trans hqx)]
  unfold primeLabelLeft reciprocalPrimeProduct
  apply div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) ?_ ?_
  · apply Finset.prod_pos
    intro r hr
    exact inv_pos.mpr (strict_factor_pos r (by linarith [(mem_primeInterval.mp hr).2.1]))
  · apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro r hr
      obtain ⟨hrp,hqr,hrx⟩ := mem_primeInterval.mp hr
      have hrne : r ≠ p := by rintro rfl; linarith
      exact Finset.mem_erase.mpr ⟨hrne,mem_primeInterval.mpr ⟨hrp,by linarith,hrx⟩⟩
    · intro r hr
      exact (reciprocalFactor_one_le r (by linarith [(mem_primeInterval.mp hr).2.1])).trans'
        zero_le_one
    · intro r hr _
      exact reciprocalFactor_one_le r (h2.trans_le
        (mem_primeInterval.mp (Finset.mem_erase.mp hr).2).2.1)

theorem primeLabelRight_le_log (x : ℝ) (p : ℕ) (hp : p.Prime)
    (h2 : (2:ℝ) < p) (hpx : (p:ℝ) < x) : primeLabelRight x p ≤ Real.log x := by
  rw [right_endpoint_formula x p hp h2 hpx]
  have hone : 1 ≤ ∏ r ∈ (primeInterval p x).erase p, (UpperProduct.sieveFactor r)⁻¹ := by
    apply Finset.one_le_prod₀
    intro r hr
    exact reciprocalFactor_one_le r (h2.trans_le
      (mem_primeInterval.mp (Finset.mem_erase.mp hr).2).2.1)
  simpa using div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : 1 ≤ x))
    zero_lt_one hone

def TailPrimeProductEstimate : Prop :=
  ∀ u v : ℝ, 23 ≤ u → u < v →
    Real.log (reciprocalPrimeProduct u v) - Real.log (Real.log v / Real.log u) ≤
      harmonicErrorBudget u v + 1/(u-2)

theorem smallPrime_bounds {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 3 ≤ p ∧ p ≤ 19 := by
  simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem smallModulus_log (small : Finset ℕ) (hs : small ⊆ smallPrimes) :
    Real.log ((∏ p ∈ small, p : ℕ) : ℝ) < 15.4 := by
  have hle : (∏ p ∈ small, p) ≤ ∏ p ∈ smallPrimes, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le hs
    intro p hp _
    exact (smallPrime_bounds hp).1.one_le
  have htotal : (∏ p ∈ smallPrimes, p) = 3*5*7*11*13*17*19 := by decide
  rw [htotal] at hle
  have hpos : 0 < ∏ p ∈ small, p := Finset.prod_pos fun p hp => (smallPrime_bounds (hs hp)).1.pos
  exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)).trans_lt
    UpperSupport.small_prime_support

/-- A bound on the actual integer modulus, including all primes expanded
by exact inclusion-exclusion. The label condition refers to the actual
product of all primes in [p,x), as in Section 3. -/
theorem retained_real_modulus (hprod : TailPrimeProductEstimate)
    (x level : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ level) :
    Real.log (realModulus small large : ℝ) ≤ (level+25)/0.9879+15.4 := by
  have hbound := UpperSupport.prime_modulus_support large label level
    (fun p hp => ⟨(hl p hp).1,(hl p hp).2.1⟩)
    (by
      intro p hp
      have hm := hl p hp
      have hp23 : (23:ℝ) ≤ p := by exact_mod_cast hm.2.1
      have hp2 : (2:ℝ) < p := by linarith
      exact (UpperSupport.label_from_interval_product p x (reciprocalPrimeProduct p x)
        hp2 (by linarith [hm.2.2]) hx (reciprocalPrimeProduct_pos p x hp2)
        (hprod p x hp23 hm.2.2)).trans (hlabel p hp))
    hretain
  have hspos : 0 < (∏ p ∈ small, p : ℕ) := Finset.prod_pos fun p hp =>
    (smallPrime_bounds (hs hp)).1.pos
  have hlpos : 0 < (∏ p ∈ large, p : ℕ) := Finset.prod_pos fun p hp => (hl p hp).1.pos
  unfold realModulus
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hspos.ne') (by exact_mod_cast hlpos.ne')]
  have hlog : Real.log ((∏ p ∈ large, p : ℕ) : ℝ) = ∑ p ∈ large, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hl p hp).1.ne_zero)]
  rw [hlog]
  linarith [smallModulus_log small hs]

theorem ordinary_support (hprod : TailPrimeProductEstimate)
    (L x : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hL : 4600 ≤ L) (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ 0.4786*L) :
    Real.log (realModulus small large : ℝ) < L/2 - (7/2)*Real.log L - 1.2 :=
  (retained_real_modulus hprod x _ small large label hx hs hl hlabel hretain).trans_lt
    (UpperSupport.support_halfline L hL).1

theorem switched_support (hprod : TailPrimeProductEstimate)
    (L x : ℝ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hL : 4600 ≤ L) (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ 0.474*L) :
    Real.log (realModulus small large : ℝ) < L/2 - 6*Real.log L - 1.5 :=
  (retained_real_modulus hprod x _ small large label hx hs hl hlabel hretain).trans_lt
    (UpperSupport.support_halfline L hL).2

theorem distinguished_support (hprod : TailPrimeProductEstimate)
    (L x : ℝ) (q : ℕ) (small large : Finset ℕ) (label : ℕ → ℝ)
    (hL : 4600 ≤ L) (hq : q.Prime) (hx : 409.4 ≤ Real.log x) (hs : small ⊆ smallPrimes)
    (hl : ∀ p ∈ large, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ large, primeLabelLeft x p ≤ label p)
    (hretain : ∑ p ∈ large, label p ≤ 0.4786*L - Real.log q) :
    Real.log ((q * realModulus small large : ℕ) : ℝ) < L/2 - (7/2)*Real.log L - 1.2 := by
  have happ := retained_real_modulus hprod x _ small large label hx hs hl hlabel hretain
  have hm : 0 < realModulus small large := Nat.mul_pos
    (Finset.prod_pos fun p hp => (smallPrime_bounds (hs hp)).1.pos)
    (Finset.prod_pos fun p hp => (hl p hp).1.pos)
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hm.ne')]
  exact (UpperSupport.distinguished_prime_support _ _ _
    (Real.log_nonneg (by exact_mod_cast hq.one_le)) happ).trans_lt
    (UpperSupport.support_halfline L hL).1

private theorem prime_of_prod (q : ℕ) (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.ne_one] at hd
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hs p (by simp))).mp h with hbad | heq
      · exact (hq.ne_one hbad).elim
      · simp [heq]
    · exact Finset.mem_insert_of_mem (ih (fun a ha => hs a (Finset.mem_insert_of_mem ha)) h)

theorem factor_below_cutoff (x : ℝ) (small large : Finset ℕ)
    (hs : ∀ p ∈ small, p.Prime ∧ (p:ℝ) < x)
    (hl : ∀ p ∈ large, p.Prime ∧ (p:ℝ) < x)
    (r : ℕ) (hr : r.Prime) (hd : r ∣ realModulus small large) : (r:ℝ) < x := by
  rcases hr.dvd_mul.mp hd with h | h
  · exact (hs r (prime_of_prod r hr small (fun p hp => (hs p hp).1) h)).2
  · exact (hl r (prime_of_prod r hr large (fun p hp => (hl p hp).1) h)).2

theorem distinguished_prime_unique (x : ℝ) (q r : ℕ) (small large : Finset ℕ)
    (hq : q.Prime) (hr : r.Prime) (hrx : x ≤ (r:ℝ))
    (hs : ∀ p ∈ small, p.Prime ∧ (p:ℝ) < x)
    (hl : ∀ p ∈ large, p.Prime ∧ (p:ℝ) < x)
    (hd : r ∣ q * realModulus small large) : r = q := by
  rcases hr.dvd_mul.mp hd with h | h
  · rcases (Nat.dvd_prime hq).mp h with hone | heq
    · exact (hr.ne_one hone).elim
    · exact heq
  · exact (not_lt_of_ge hrx (factor_below_cutoff x small large hs hl r hr h)).elim

private theorem coprime_prod (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Coprime N) :
    (∏ p ∈ s, p).Coprime N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hs p (by simp)).mul_left (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)))

theorem actual_modulus_coprime (N : ℕ) (small large : Finset ℕ)
    (hs : ∀ p ∈ small, p.Prime ∧ ¬p ∣ N) (hl : ∀ p ∈ large, p.Prime ∧ ¬p ∣ N) :
    (realModulus small large).Coprime N :=
  (coprime_prod N small (fun p hp => (hs p hp).1.coprime_iff_not_dvd.mpr (hs p hp).2)).mul_left
    (coprime_prod N large (fun p hp => (hl p hp).1.coprime_iff_not_dvd.mpr (hl p hp).2))

theorem distinguished_representation_unique (x : ℝ) (q r : ℕ) (d small large : Finset ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqx : x ≤ (q:ℝ))
    (hs : ∀ p ∈ small, p.Prime ∧ (p:ℝ) < x)
    (hl : ∀ p ∈ large, p.Prime ∧ (p:ℝ) < x)
    (heq : q * (∏ p ∈ d, p) = r * realModulus small large) :
    q = r ∧ (∏ p ∈ d, p) = realModulus small large := by
  have hd : q ∣ r * realModulus small large := ⟨_, heq.symm⟩
  have hqr := distinguished_prime_unique x r q small large hr hq hqx hs hl hd
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq.pos heq⟩

/-- The cutoffs used in the ordinary, distinguished-prime and
switched branches satisfy the lower label endpoint bound as well as
the untested-singleton hypothesis. -/
theorem branch_parameters (N : ℕ) (hL : 4600 ≤ Real.log N) :
    let z := (N:ℝ)^(0.089:ℝ)
    let y := (N:ℝ)^(1/3:ℝ)
    409.4 ≤ Real.log z ∧ 409.4 ≤ Real.log y ∧
    Real.log z ≤ 0.4786 * Real.log N ∧ Real.log y ≤ 0.474 * Real.log N ∧
    ∀ q : ℕ, q.Prime → (q:ℝ) < y → Real.log z ≤ 0.4786 * Real.log N - Real.log q := by
  have hn : 0 < (N:ℝ) := by
    by_contra! h
    have hzero : (N:ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.log_zero] at hL
    linarith
  dsimp only
  rw [Real.log_rpow hn,Real.log_rpow hn]
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  intro q hq hqy
  have hl := Real.log_lt_log (by exact_mod_cast hq.pos) hqy
  rw [Real.log_rpow hn] at hl
  linarith

/-- Translate the logarithmic support inequalities back to the
progression level H = sqrt(N)/log(N)^k for the actual integer modulus. -/
theorem modulus_below_H (N m : ℕ) (k slack : ℝ) (hL : 4600 ≤ Real.log N)
    (hslack : 0 ≤ slack)
    (hm : Real.log m < Real.log N / 2 - k * Real.log (Real.log N) - slack) :
    (m:ℝ) < Real.sqrt N / (Real.log N)^k := by
  have hn : 0 < (N:ℝ) := by
    by_contra! h
    have hzero : (N:ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.log_zero] at hL
    linarith
  have hlog : 0 < Real.log N := by linarith
  have hsqrt := Real.sqrt_pos.mpr hn
  have hrpow := Real.rpow_pos_of_pos hlog k
  by_cases hz : m = 0
  · subst m
    simpa using div_pos hsqrt hrpow
  · apply (Real.log_lt_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hz) (div_pos hsqrt hrpow)).mp
    rw [Real.log_div hsqrt.ne' hrpow.ne',Real.log_sqrt hn.le,Real.log_rpow hlog]
    linarith

end
end ChenSections.UpperSupportProof
