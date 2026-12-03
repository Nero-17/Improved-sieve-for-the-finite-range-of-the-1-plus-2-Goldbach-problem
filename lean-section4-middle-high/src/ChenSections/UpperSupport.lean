import Mathlib

namespace ChenSections.UpperSupport

open scoped BigOperators

/-- At most two distinct prime divisors of a squarefree survivor below
`y^3` can lie above the strict sieve cutoff, including its boundary. -/
theorem at_most_two_large_factors (m : ℕ) (y : ℝ)
    (hsq : Squarefree m) (hy : 1 ≤ y) (hm : (m : ℝ) < y ^ 3) :
    (m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ))).card ≤ 2 := by
  classical
  by_contra! hcard
  have hpower : y ^ 3 ≤ y ^ (m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ))).card :=
    pow_le_pow_right₀ hy (by omega)
  have hprod : (∏ _p ∈ m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ)), y) ≤
      ∏ p ∈ m.primeFactors, (p : ℝ) := by
    apply Finset.prod_mono_of_subset_of_one_le₀ (Finset.filter_subset _ _)
    · intro p hp
      linarith
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp _
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Finset.prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq] at hprod
  exact (not_lt_of_ge (hpower.trans hprod)) hm

/-- The survivor case charged to the switched sequence has one small
factor and precisely two large factors. -/
theorem one_small_forces_three (m : ℕ) (y : ℝ)
    (hsq : Squarefree m) (hy : 1 ≤ y) (hm : (m : ℝ) < y ^ 3)
    (hthree : 3 ≤ m.primeFactors.card)
    (hone : (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1) :
    m.primeFactors.card = 3 ∧
    (m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ))).card = 2 := by
  classical
  have hlarge := at_most_two_large_factors m y hsq hy hm
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := m.primeFactors) (fun p : ℕ => (p : ℝ) < y)
  simp only [not_lt] at hsplit
  omega

/-- A squarefree survivor with precisely one factor below `y` gives the
actual ordered prime triple used in the switch, including `q < y ≤ r < s`. -/
theorem switched_triple (m : ℕ) (z y : ℝ) (hsq : Squarefree m) (hy : 1 ≤ y)
    (hm : (m : ℝ) < y ^ 3) (hthree : 3 ≤ m.primeFactors.card)
    (hsift : ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hone : (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ z ≤ (q : ℝ) ∧
      (q : ℝ) < y ∧ y ≤ (r : ℝ) ∧ r < s ∧ m = q*r*s := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
  obtain ⟨r, s, hrs, hlarge⟩ := Finset.card_eq_two.mp
    (one_small_forces_three m y hsq hy hm hthree hone).2
  have hqmem : q ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) := by simp [hq]
  have hrmem : r ∈ m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ)) := by simp [hlarge]
  have hsmem : s ∈ m.primeFactors.filter (fun p : ℕ => y ≤ (p : ℝ)) := by simp [hlarge]
  obtain ⟨hqm, hqy⟩ := Finset.mem_filter.mp hqmem
  obtain ⟨hrm, hyr⟩ := Finset.mem_filter.mp hrmem
  obtain ⟨hsm, hys⟩ := Finset.mem_filter.mp hsmem
  have hset : m.primeFactors = {q,r,s} := by
    ext p
    constructor
    · intro hp
      by_cases hl : (p : ℝ) < y
      · have hpm : p ∈ m.primeFactors.filter (fun n : ℕ => (n : ℝ) < y) :=
          Finset.mem_filter.mpr ⟨hp,hl⟩
        rw [hq, Finset.mem_singleton] at hpm
        simp [hpm]
      · have hpm : p ∈ m.primeFactors.filter (fun n : ℕ => y ≤ (n : ℝ)) :=
          Finset.mem_filter.mpr ⟨hp, le_of_not_gt hl⟩
        rw [hlarge] at hpm
        exact Finset.mem_insert_of_mem hpm
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> assumption
  have hqr : q ≠ r := by rintro rfl; linarith
  have hqs : q ≠ s := by rintro rfl; linarith
  have hmprod : m = q*r*s := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hset]
    simp [hqr, hqs, hrs, mul_assoc]
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hrp := Nat.prime_of_mem_primeFactors hrm
  have hsp := Nat.prime_of_mem_primeFactors hsm
  rcases lt_or_gt_of_ne hrs with h | h
  · exact ⟨q,r,s,hqp,hrp,hsp,hsift q hqm,hqy,hyr,h,hmprod⟩
  · exact ⟨q,s,r,hqp,hsp,hrp,hsift q hqm,hqy,hys,h,by simpa [mul_comm, mul_assoc,
      mul_left_comm] using hmprod⟩

private theorem reciprocal_square_step (x : ℝ) (hx : 2 ≤ x) :
    1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hpos : 0 < x := by linarith
  have hpred : 0 < x - 1 := by linarith
  field_simp
  nlinarith

/-- Telescoping comparison for the charge of repeated prime factors.
The bound applies to every finite truncation, as needed for factors
whose squares divide a positive integer below `N`. -/
theorem reciprocal_square_telescope (k count : ℕ) (hk : 2 ≤ k) :
    (∑ j ∈ Finset.range count, 1 / ((k : ℝ) + j) ^ 2) ≤
      1 / ((k : ℝ) - 1) - 1 / ((k : ℝ) + count - 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  induction count with
  | zero => simp
  | succ count ih =>
    have hx : (2 : ℝ) ≤ (k : ℝ) + count := by
      have : (0 : ℝ) ≤ count := by positivity
      linarith
    have h := reciprocal_square_step ((k : ℝ) + count) hx
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rw [show (k : ℝ) + ((count : ℝ) + 1) - 1 = k + count by ring]
    linarith

/-- For any integer starting at or above `z ≥ 2`, the repeated-square
charge of the sieve is at most `2N/z`. -/
theorem repeated_square_charge (N z : ℝ) (k count : ℕ) (hN : 0 ≤ N)
    (hz : 2 ≤ z) (hkz : z ≤ k) :
    N * (∑ j ∈ Finset.range count, 1 / ((k : ℝ) + j) ^ 2) ≤ 2 * N / z := by
  have hk' : (2 : ℝ) ≤ k := hz.trans hkz
  have hk : 2 ≤ k := by exact_mod_cast hk'
  have hcharge := reciprocal_square_telescope k count hk
  have hkpos : 0 < (k : ℝ) - 1 := by linarith
  have hlast : 0 ≤ 1 / ((k : ℝ) + count - 1) := by
    apply one_div_nonneg.mpr
    have : (0 : ℝ) ≤ count := by positivity
    linarith
  have hcompare : 1 / ((k : ℝ) - 1) ≤ 2 / z := by
    apply (div_le_div_iff₀ hkpos (by linarith : 0 < z)).2
    linarith
  calc
    _ ≤ N * (2 / z) := mul_le_mul_of_nonneg_left (by linarith) hN
    _ = _ := by ring

/-- The actual cardinality bound for nonsquarefree sifted complements:
each member of an arbitrary finite set of survivors is a positive
integer at most `N`, and every prime factor of each member is at
least the real cutoff `z`. -/
theorem nonsquarefree_survivor_count (N : ℕ) (z : ℝ) (hz : 2 ≤ z)
    (survivors : Finset ℕ) (hinterval : survivors ⊆ Finset.Icc 1 N)
    (hbad : ∀ m ∈ survivors, ¬ Squarefree m)
    (hsift : ∀ m ∈ survivors, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) :
    (survivors.card : ℝ) ≤ 2 * N / z := by
  classical
  let k := ⌈z⌉₊
  have hkz : z ≤ k := Nat.le_ceil z
  have hk : 2 ≤ k := by exact_mod_cast hz.trans hkz
  let block (j : ℕ) := (Finset.Icc 1 (N / (k + j)^2)).image
    (fun t : ℕ => (k + j)^2 * t)
  have hcover : survivors ⊆ (Finset.range (N+1)).biUnion block := by
    intro m hm
    have hmI := Finset.mem_Icc.mp (hinterval hm)
    obtain ⟨p, hprime, hdvd⟩ : ∃ p : ℕ, p.Prime ∧ p*p ∣ m := by
      by_contra! h
      exact hbad m hm (Nat.squarefree_iff_prime_squarefree.mpr h)
    have hpm : p ∣ m := (dvd_mul_right p p).trans hdvd
    have hpk : k ≤ p := Nat.ceil_le.mpr (hsift m hm p hprime hpm)
    have hpN : p ≤ N := (Nat.le_of_dvd hmI.1 hpm).trans hmI.2
    have hidx : k + (p - k) = p := by omega
    refine Finset.mem_biUnion.mpr ⟨p-k, Finset.mem_range.mpr (by omega), ?_⟩
    have hpSq : p^2 ∣ m := by simpa [pow_two] using hdvd
    obtain ⟨t, hmt⟩ := hpSq
    change m ∈ (Finset.Icc 1 (N / (k + (p-k))^2)).image _
    rw [hidx]
    apply Finset.mem_image.mpr
    refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · by_contra! h
      have ht : t = 0 := by omega
      simp [ht] at hmt
      omega
    · apply (Nat.le_div_iff_mul_le (pow_pos hprime.pos 2)).2
      simpa only [Nat.mul_comm t, ← hmt] using hmI.2
    · exact hmt.symm
  have hblock (j : ℕ) : (block j).card ≤ N / (k+j)^2 := by
    unfold block
    calc
      _ ≤ (Finset.Icc 1 (N / (k+j)^2)).card := Finset.card_image_le
      _ = _ := by simp [Nat.card_Icc]
  have hcard : survivors.card ≤ ∑ j ∈ Finset.range (N+1), N / (k+j)^2 := by
    calc
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Finset.range (N+1), (block j).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun j _ => hblock j
  have hcast : (survivors.card : ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (↑(N / (k+j)^2) : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ _ := hcast
    _ ≤ ∑ j ∈ Finset.range (N+1), (N : ℝ) * (1 / ((k : ℝ) + j)^2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_one_div]
      apply (le_div_iff₀ ?_).2
      · exact_mod_cast Nat.div_mul_le_self N ((k+j)^2)
      · have hj : 0 < k + j := by omega
        exact pow_pos (by exact_mod_cast hj) 2
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := repeated_square_charge N z k (N+1) (by positivity) hz hkz

/-- The actual switched sieve is a count of triples, so distinct
triples giving the same value of `N-qrs` retain their multiplicity. -/
noncomputable def siftedSwitchedTriples (N : ℕ) (z y : ℝ) :
    Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ z ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < y ∧
    y ≤ (t.2.1 : ℝ) ∧ t.2.1 ≤ t.2.2 ∧ t.1*t.2.1*t.2.2 < N ∧
    (t.1*t.2.1*t.2.2).Coprime N ∧
    ∀ p ∈ (N - t.1*t.2.1*t.2.2).primeFactors, p ∣ N ∨ y ≤ (p : ℝ)

/-- The positive triple contribution is bounded with the multiplicity
of the paper's switched sequence. -/
theorem switched_survivor_count (N : ℕ) (z y : ℝ) (hy : 1 ≤ y)
    (hcube : (N : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < N)
    (hprime : ∀ m ∈ survivors, (N-m).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime N)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ))
    (hspecial : ∀ m ∈ survivors, Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card = 1 ∧ y ≤ (↑(N-m) : ℝ)) :
    survivors.card ≤ (siftedSwitchedTriples N z y).card := by
  classical
  have hcover : survivors ⊆ (siftedSwitchedTriples N z y).image
      (fun t => t.1*t.2.1*t.2.2) := by
    intro m hm
    have hmI := hinterval m hm
    obtain ⟨hsq, hthree, hone, hpbig⟩ := hspecial m hm
    have hmreal : (m : ℝ) < y^3 := lt_of_lt_of_le (by exact_mod_cast hmI.2) hcube
    obtain ⟨q,r,s,hq,hr,hs,hzq,hqy,hyr,hrs,hprod⟩ :=
      switched_triple m z y hsq hy hmreal hthree (hsift m hm) hone
    have hqN : q < N := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show q ∣ m from ⟨r*s, by rw [hprod]; ring⟩)) hmI.2
    have hrN : r < N := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show r ∣ m from ⟨q*s, by rw [hprod]; ring⟩)) hmI.2
    have hsN : s < N := lt_of_le_of_lt (Nat.le_of_dvd hmI.1
      (show s ∣ m by simp [hprod])) hmI.2
    refine Finset.mem_image.mpr ⟨(q,r,s), ?_, hprod.symm⟩
    unfold siftedSwitchedTriples
    apply Finset.mem_filter.mpr
    refine ⟨by simp [hqN, hrN, hsN], hq, hr, hs, hzq, hqy, hyr, hrs.le, ?_, ?_, ?_⟩
    · exact hprod ▸ hmI.2
    · exact hprod ▸ hcoprime m hm
    · change ∀ p ∈ (N-q*r*s).primeFactors, p ∣ N ∨ y ≤ (p : ℝ)
      rw [← hprod]
      intro p hp
      right
      have hpdiv := Nat.dvd_of_mem_primeFactors hp
      rcases (Nat.dvd_prime (hprime m hm)).mp hpdiv with h | h
      · have hh := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      · simpa [h] using hpbig
  exact (Finset.card_le_card hcover).trans Finset.card_image_le

private theorem small_complement_primes (N : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (survivors : Finset ℕ) (hinterval : ∀ m ∈ survivors, m < N)
    (hsmall : ∀ m ∈ survivors, (↑(N-m) : ℝ) < y) : (survivors.card : ℝ) ≤ y := by
  have hcard : survivors.card ≤ (Finset.Icc 1 ⌊y⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      change N-m ∈ Finset.Icc 1 ⌊y⌋₊
      refine Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hinterval m hm), ?_⟩
      exact Nat.le_floor (hsmall m hm).le
    · intro m hm n hn heq
      change N-m = N-n at heq
      have := hinterval m hm
      have := hinterval n hn
      omega
  simp [Nat.card_Icc] at hcard
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le hy)

/-- Summed form of equation (tail-chen) for any subset of the
sifted complements. The middle-divisor charge is summed by survivors.
The next lemma gives the equivalent sum by primes. -/
theorem chen_sieve_count (N : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (N : ℝ) ≤ y ^ 3) (survivors : Finset ℕ)
    (hinterval : ∀ m ∈ survivors, 0 < m ∧ m < N)
    (hprime : ∀ m ∈ survivors, (N-m).Prime)
    (hcoprime : ∀ m ∈ survivors, m.Coprime N)
    (hsift : ∀ m ∈ survivors, ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)) :
    (survivors.card : ℝ)
      - (∑ m ∈ survivors, (↑(m.primeFactors.filter
          (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) / 2
      - (siftedSwitchedTriples N z y).card / 2 - 2*N/z - y - 1 ≤
    (↑(survivors.filter (fun m : ℕ => 2 ≤ m ∧ Squarefree m ∧
      m.primeFactors.card ≤ 2)).card : ℝ) := by
  classical
  let small (m : ℕ) := (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card
  let good (m : ℕ) : Prop := 2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2
  let switched (m : ℕ) : Prop := Squarefree m ∧ 3 ≤ m.primeFactors.card ∧
    small m = 1 ∧ y ≤ (↑(N-m) : ℝ)
  have hcharge (m : ℕ) (hm : m ∈ survivors) :
      (1 : ℝ) - small m / 2 ≤
      (if good m then 1 else 0) + (if switched m then 1 else 0) / 2 +
      (if ¬ Squarefree m then 1 else 0) + (if (↑(N-m) : ℝ) < y then 1 else 0) +
      (if m = 1 then 1 else 0) := by
    have hs0 : (0 : ℝ) ≤ small m := by positivity
    by_cases hun : m = 1
    · simp only [ite_eq_left hun]
      split_ifs <;> linarith
    by_cases hs : Squarefree m
    · by_cases htwo : m.primeFactors.card ≤ 2
      · have hg : good m := ⟨by have := (hinterval m hm).1; omega, hs, htwo⟩
        simp only [ite_eq_left hg, ite_eq_right hun, ite_eq_right (not_not_intro hs)]
        split_ifs <;> linarith
      have hmreal : (m : ℝ) < y^3 :=
        lt_of_lt_of_le (by exact_mod_cast (hinterval m hm).2) hcube
      have hlarge := at_most_two_large_factors m y hs hy hmreal
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := m.primeFactors) (fun p : ℕ => (p : ℝ) < y)
      simp only [not_lt] at hsplit
      have hsmallPos : 1 ≤ small m := by unfold small; omega
      by_cases hone : small m = 1
      · by_cases hp : (↑(N-m) : ℝ) < y
        · simp only [hone, Nat.cast_one, ite_eq_left hp]; split_ifs <;> norm_num
        · have hsw : switched m := ⟨hs, by omega, hone, le_of_not_gt hp⟩
          simp only [hone, Nat.cast_one, ite_eq_left hsw]; split_ifs <;> norm_num
      · have htwoSmall : (2 : ℝ) ≤ small m := by
          exact_mod_cast (show 2 ≤ small m by omega)
        split_ifs <;> linarith
    · simp only [ite_eq_left hs]
      split_ifs <;> linarith
  have hi (P : ℕ → Prop) [DecidablePred P] :
      (∑ m ∈ survivors, if P m then (1:ℝ) else 0) = (survivors.filter P).card := by
    rw [← Finset.sum_filter]
    simp
  have hsum := Finset.sum_le_sum hcharge
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    hi, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hbad := nonsquarefree_survivor_count N z hz
    (survivors.filter (fun m => ¬ Squarefree m))
    (by intro m hm; have h := hinterval m (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨h.1, h.2.le⟩)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
    (by intro m hm p hp hpd
        have h := (Finset.mem_filter.mp hm).1
        exact hsift m h p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(hinterval m h).1.ne'⟩))
  have hsw := switched_survivor_count N z y hy hcube (survivors.filter switched)
    (fun m hm => hinterval m (Finset.mem_filter.mp hm).1)
    (fun m hm => hprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hcoprime m (Finset.mem_filter.mp hm).1)
    (fun m hm => hsift m (Finset.mem_filter.mp hm).1)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hsw' : ((survivors.filter switched).card : ℝ) ≤
      (siftedSwitchedTriples N z y).card := by exact_mod_cast hsw
  have hshort := small_complement_primes N y (by linarith)
    (survivors.filter (fun m => (↑(N-m) : ℝ) < y))
    (fun m hm => (hinterval m (Finset.mem_filter.mp hm).1).2)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hunit : (survivors.filter (fun m => m = 1)).card ≤ 1 := by
    calc
      _ ≤ ({1} : Finset ℕ).card := Finset.card_le_card (by
        intro m hm; simpa using (Finset.mem_filter.mp hm).2)
      _ = _ := by simp
  have hunit' : (↑(survivors.filter (fun m => m = 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast hunit
  change (survivors.card : ℝ) - (∑ m ∈ survivors, (small m : ℝ)) / 2 -
    (siftedSwitchedTriples N z y).card / 2 - 2*N/z - y - 1 ≤ (survivors.filter good).card
  linarith only [hsum, hbad, hsw', hshort, hunit']

/-- Interchange the order in the divisor charge. -/
theorem divisor_double_count (survivors primes : Finset ℕ) :
    (∑ m ∈ survivors, (primes.filter (fun q : ℕ => q ∣ m)).card) =
    ∑ q ∈ primes, (survivors.filter (fun m : ℕ => q ∣ m)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- Sifted complements in the lower (positive) branch of (tail-chen).
For complements coprime to `N`, every prime factor is a sieve prime. -/
noncomputable def ordinarySurvivors (N : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 N).filter fun m => (N-m).Prime ∧ m.Coprime N ∧
    ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)

/-- Equivalence with the paper's convention that the original prime
does not divide `N` and only primes coprime to `N` are sifted. -/
theorem mem_ordinarySurvivors (N m : ℕ) (z : ℝ) :
    m ∈ ordinarySurvivors N z ↔
      0 < m ∧ m < N ∧ (N-m).Prime ∧ ¬ (N-m) ∣ N ∧
      ∀ q ∈ m.primeFactors, ¬ q ∣ N → z ≤ (q:ℝ) := by
  classical
  have hcop (hm : m ≤ N) : m.Coprime N ↔ (N-m).Coprime N := by
    rw [← Nat.coprime_sub_self_right hm,
      ← Nat.coprime_sub_self_right (show N-m ≤ N by omega), Nat.sub_sub_self hm]
    exact Nat.coprime_comm
  simp only [ordinarySurvivors, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hpos,hm⟩, hp, hc, hs⟩
    exact ⟨hpos,hm,hp,hp.coprime_iff_not_dvd.mp ((hcop hm.le).mp hc),
      fun q hq _ => hs q hq⟩
  · rintro ⟨hpos,hm,hp,hnd,hs⟩
    have hc := (hcop hm.le).mpr (hp.coprime_iff_not_dvd.mpr hnd)
    refine ⟨⟨hpos,hm⟩,hp,hc,?_⟩
    intro q hq
    apply hs q hq
    intro hqN
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hqN
    change m.gcd N = 1 at hc
    rw [hc] at hdiv
    exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.dvd_one.mp hdiv)

noncomputable def mediumPrimes (N : ℕ) (z y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun p => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < y

/-- The exact unnormalised Chen sieve bound (tail-chen), with the
same count of primes and squarefree complements used in the paper's
upper-range proposition. -/
theorem tail_chen (N : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hcube : (N : ℝ) ≤ y^3) :
    ((ordinarySurvivors N z).card : ℝ) -
      (∑ q ∈ mediumPrimes N z y,
        (↑((ordinarySurvivors N z).filter (fun m => q ∣ m)).card : ℝ)) / 2 -
      (siftedSwitchedTriples N z y).card / 2 - 2*N/z - y - 1 ≤
    (↑((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧
      Squarefree (N-p) ∧ (N-p).primeFactorsList.length ≤ 2)).card : ℝ) := by
  classical
  have hmem (m : ℕ) (hm : m ∈ ordinarySurvivors N z) :
      (0 < m ∧ m < N) ∧ (N-m).Prime ∧ m.Coprime N ∧
        ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := by
    simpa [ordinarySurvivors] using hm
  have h := chen_sieve_count N z y hz hy hcube (ordinarySurvivors N z)
    (fun m hm => (hmem m hm).1) (fun m hm => (hmem m hm).2.1)
    (fun m hm => (hmem m hm).2.2.1) (fun m hm => (hmem m hm).2.2.2)
  have hfactors (m : ℕ) (hm : m ∈ ordinarySurvivors N z) :
      m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) =
      (mediumPrimes N z y).filter (fun q => q ∣ m) := by
    ext q
    simp only [mediumPrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hqm, hqy⟩
      obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
      have hqN := (Nat.le_of_dvd (hmem m hm).1.1 hqd).trans_lt (hmem m hm).1.2
      exact ⟨⟨hqN,hq,(hmem m hm).2.2.2 q hqm,hqy⟩,hqd⟩
    · rintro ⟨⟨_,hq,_,hqy⟩,hqd⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,(hmem m hm).1.1.ne'⟩,hqy⟩
  have htot : (∑ m ∈ ordinarySurvivors N z,
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) < y)).card) =
      ∑ q ∈ mediumPrimes N z y, ((ordinarySurvivors N z).filter (fun m => q ∣ m)).card := by
    calc
      _ = ∑ m ∈ ordinarySurvivors N z,
          ((mediumPrimes N z y).filter (fun q => q ∣ m)).card :=
        Finset.sum_congr rfl (fun m hm => congrArg Finset.card (hfactors m hm))
      _ = _ := divisor_double_count _ _
  have htot' := congrArg (fun n : ℕ => (n : ℝ)) htot
  push_cast at htot'
  rw [show (∑ m ∈ ordinarySurvivors N z, (↑(m.primeFactors.filter
      (fun p : ℕ => (p : ℝ) < y)).card : ℝ)) = _ from htot'] at h
  apply h.trans
  exact_mod_cast (show ((ordinarySurvivors N z).filter fun m : ℕ =>
      2 ≤ m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2).card ≤
      ((Finset.range N).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧
        Squarefree (N-p) ∧ (N-p).primeFactorsList.length ≤ 2)).card by
    apply Finset.card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨hms,h2,hsq,hcard⟩ := Finset.mem_filter.mp hm
      obtain ⟨⟨hm0,hmN⟩,hpp,_,_⟩ := hmem m hms
      have hlength : m.primeFactors.card = m.primeFactorsList.length :=
        List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
      change N-m ∈ (Finset.range N).filter _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), hpp, ?_⟩
      rw [Nat.sub_sub_self hmN.le]
      exact ⟨h2,hsq,hlength ▸ hcard⟩
    · intro m hm n hn heq
      change N-m = N-n at heq
      have := (hmem m (Finset.mem_filter.mp hm).1).1
      have := (hmem n (Finset.mem_filter.mp hn).1).1
      omega)

/-- The manuscript's cutoffs satisfy all three hypotheses of
`tail_chen` on the upper half-line. -/
theorem tail_cutoffs (N : ℕ) (hL : 4600 ≤ Real.log N) :
    2 ≤ (N : ℝ) ^ (0.089 : ℝ) ∧
    1 ≤ (N : ℝ) ^ (1/3 : ℝ) ∧ ((N : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = N := by
  have hpos : 0 < (N : ℝ) := by
    by_contra! hn
    have hz : (N : ℝ) = 0 := le_antisymm hn (by positivity)
    rw [hz, Real.log_zero] at hL
    linarith
  simp only [Real.rpow_def_of_pos hpos]
  refine ⟨?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (Real.log N * 0.089)]
  · linarith [Real.add_one_le_exp (Real.log N * (1/3))]
  · rw [← Real.exp_nat_mul]
    convert Real.exp_log hpos using 1
    norm_num
    ring

/-- The passage from the endpoint prime-product error to the lower
bound on a label. The error multiplying `log p` is at most 0.0001. -/
theorem label_from_error (logPrime lowerLabel loss : ℝ)
    (hlower : logPrime - loss - 0.0001 * logPrime ≤ lowerLabel) :
    0.9879 * logPrime - max (loss - 0.012 * logPrime) 0 ≤ lowerLabel := by
  have h := le_max_left (loss - 0.012 * logPrime) (0 : ℝ)
  linarith

/-- The last, untested prime costs no more than the surplus in the
preceding Rosser prefix test. -/
theorem retained_last_label (prefixSum previous last level : ℝ) (hprev : 0 ≤ previous)
    (horder : last ≤ previous) (htest : prefixSum + 2 * previous < level) :
    prefixSum + last < level := by linarith

/-- A reversed prefix starts with its last (smallest) label. The upper
Rosser test is imposed at odd lengths and the lower at even lengths. -/
def passesPrefixTests (upper : Bool) (level : ℝ) : List ℝ → Prop
  | [] => True
  | last :: rest =>
      passesPrefixTests upper level rest ∧
        ((rest.length + 1) % 2 = (if upper then 1 else 0) →
          (last :: rest).sum + 2 * last < level)

/-- Every retained decreasing prime prefix respects the label level,
including the untested singleton and the case of an untested last
position. Labels are supplied in reverse order. -/
theorem retained_prefix_sum (upper : Bool) (level : ℝ) (labels : List ℝ)
    (hlevel : 0 ≤ level)
    (hlabel : ∀ x ∈ labels, 0 ≤ x ∧ x ≤ level)
    (horder : labels.Pairwise (· ≤ ·))
    (hpass : passesPrefixTests upper level labels) : labels.sum ≤ level := by
  cases labels with
  | nil => simpa using hlevel
  | cons last rest =>
    cases rest with
    | nil => simpa using (hlabel last (by simp)).2
    | cons previous rest =>
      have hprevious := (hlabel previous (by simp)).1
      have hlast := (hlabel last (by simp)).1
      have hle : last ≤ previous :=
        (List.pairwise_cons.mp horder).1 previous (by simp)
      by_cases htest : ((previous :: rest).length + 1) % 2 =
          (if upper then 1 else 0)
      · linarith [hpass.2 htest]
      · have hprevtest : (rest.length + 1) % 2 = (if upper then 1 else 0) := by
          cases upper <;> simp at htest ⊢ <;> omega
        have h := retained_last_label ((previous :: rest).sum) previous last level
          hprevious hle (hpass.1.2 hprevtest)
        simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using h.le

/-- Summing the individual label losses gives the logarithmic size of
the large-prime part. The analytic inputs here are the per-prime label
estimate and the total budget for positive losses. -/
theorem large_modulus_support (primes : Finset ℕ) (label loss : ℕ → ℝ)
    (level : ℝ)
    (hlabel : ∀ p ∈ primes, 0.9879 * Real.log p - max (loss p) 0 ≤ label p)
    (hloss : ∑ p ∈ primes, max (loss p) 0 ≤ 25)
    (hretain : ∑ p ∈ primes, label p ≤ level) :
    ∑ p ∈ primes, Real.log p ≤ (level + 25) / 0.9879 := by
  have hsum :
      0.9879 * (∑ p ∈ primes, Real.log p) ≤
      (∑ p ∈ primes, label p) + ∑ p ∈ primes, max (loss p) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun p hp => by linarith [hlabel p hp])
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.9879)).2
  linarith

private theorem divide_support_scale (x : ℝ) :
    x / 0.9879 = x * (10000 / 9879) := by
  rw [div_eq_mul_inv]
  congr 1
  norm_num

/-- The positive-label loss in the prime-product argument. -/
noncomputable def primeLabelLoss (x : ℝ) : ℝ :=
  0.44 * x ^ (-1/4 : ℝ) + 0.36 * x ^ (-1/2 : ℝ) +
    Real.log x / (x-2) - 0.012 * Real.log x

private theorem loss_rectangle (x a t c : ℝ) (ha : 2 < a) (hax : a ≤ x)
    (ht : 0 < t) (ht4 : t^4 ≤ a)
    (hlog : (1/(a-2) - 0.012) * Real.log x ≤ (1/(a-2) - 0.012) * c) :
    primeLabelLoss x ≤ 0.44 / t + 0.36 / t^2 + (1/(a-2) - 0.012) * c := by
  have hfour (e : ℝ) (he : e ≤ 0) : x ^ e ≤ t ^ ((4:ℝ)*e) := by
    rw [Real.rpow_mul ht.le, show t^(4:ℝ) = t^(4:ℕ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (ht4.trans hax) he
  have hquart := hfour (-1/4) (by norm_num)
  have hhalf := hfour (-1/2) (by norm_num)
  norm_num [Real.rpow_neg ht.le, one_div] at hquart hhalf
  have hden : 1 / (x-2) ≤ 1/(a-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hlogpos := Real.log_nonneg (show 1 ≤ x by linarith)
  have hweight := mul_le_mul_of_nonneg_right (sub_le_sub_right hden 0.012) hlogpos
  calc
    primeLabelLoss x =
        0.44 * x^(-1/4 : ℝ) + 0.36 * x^(-1/2 : ℝ) +
          (1/(x-2) - 0.012) * Real.log x := by unfold primeLabelLoss; ring
    _ ≤ 0.44*t⁻¹ + 0.36*(t^2)⁻¹ + (1/(a-2) - 0.012) * c := by
      apply add_le_add _ (hweight.trans hlog)
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [neg_div] using hquart
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [neg_div] using hhalf
    _ = _ := by ring

private theorem log_le_integer_of_upper {x : ℝ} (hx : 0 < x) (n : ℕ)
    (h : x ≤ (2.7 : ℝ)^n) : Real.log x ≤ n := by
  apply (Real.log_le_iff_le_exp hx).2
  calc
    _ ≤ _ := h
    _ ≤ (Real.exp 1)^n := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem integer_le_log_of_lower {x : ℝ} (hx : 0 < x) (n : ℕ)
    (h : (2.75 : ℝ)^n ≤ x) : (n:ℝ) ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le hx).2
  calc
    Real.exp n = (Real.exp 1)^n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (2.75 : ℝ)^n := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ _ := h

/-- Integer thousandths for a rectangular loss bound. The cutoffs
81, 256, 625, 1296 and 2401 are fourth powers. -/
private def lossThousandths (p : ℕ) : ℕ :=
  if p < 23 then 0 else if p < 81 then 490 else if p < 256 then 192 else
    if p < 625 then 93 else if p < 1296 then 41 else if p < 2401 then 5 else 0

private theorem loss_le_thousandths (p : ℕ) (hp : 23 ≤ p) :
    max (primeLabelLoss p) 0 ≤ (lossThousandths p : ℝ) / 1000 := by
  have hp23 : (23 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  apply max_le
  · unfold lossThousandths
    rw [ite_eq_right (Nat.not_lt.mpr hp)]
    by_cases h81 : p < 81
    · rw [ite_eq_left h81]
      have hx : (p:ℝ) ≤ 81 := by exact_mod_cast h81.le
      have hlog := log_le_integer_of_upper hp0 5 (by norm_num; linarith)
      have h := loss_rectangle p 23 2 5 (by norm_num) hp23 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h81]
    have hp81 : (81 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h81
    by_cases h256 : p < 256
    · rw [ite_eq_left h256]
      have hx : (p:ℝ) ≤ 256 := by exact_mod_cast h256.le
      have hlog := log_le_integer_of_upper hp0 6 (by norm_num; linarith)
      have h := loss_rectangle p 81 3 6 (by norm_num) hp81 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h256]
    have hp256 : (256 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h256
    by_cases h625 : p < 625
    · rw [ite_eq_left h625]
      have hlog := integer_le_log_of_lower hp0 5 (by norm_num; linarith)
      have h := loss_rectangle p 256 4 5 (by norm_num) hp256 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonpos_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h625]
    have hp625 : (625 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h625
    by_cases h1296 : p < 1296
    · rw [ite_eq_left h1296]
      have hlog := integer_le_log_of_lower hp0 6 (by norm_num; linarith)
      have h := loss_rectangle p 625 5 6 (by norm_num) hp625 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonpos_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h1296]
    have hp1296 : (1296 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h1296
    by_cases h2401 : p < 2401
    · rw [ite_eq_left h2401]
      have hlog := integer_le_log_of_lower hp0 7 (by norm_num; linarith)
      have h := loss_rectangle p 1296 6 7 (by norm_num) hp1296 (by norm_num) (by norm_num)
        (mul_le_mul_of_nonpos_left hlog (by norm_num))
      norm_num at h ⊢
      linarith
    rw [ite_eq_right h2401]
    have hp2401 : (2401 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h2401
    have hlog := integer_le_log_of_lower hp0 7 (by norm_num; linarith)
    have h := loss_rectangle p 2401 7 7 (by norm_num) hp2401 (by norm_num) (by norm_num)
      (mul_le_mul_of_nonpos_left hlog (by norm_num))
    norm_num at h ⊢
    linarith
  · positivity

private def trialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private def admissible (p : ℕ) : Bool :=
  trialDivisors.all fun d => p == d || p % d != 0

private theorem prime_admissible (p : ℕ) (hp : p.Prime) : admissible p = true := by
  unfold admissible
  apply List.all_eq_true.mpr
  intro d hd
  by_cases h : p = d
  · simp [h]
  · have hn : p % d ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h1 | h2
      · have hd2 : 2 ≤ d := by simp [trialDivisors] at hd; omega
        omega
      · exact h h2.symm
    simp [h, hn]

private def runningLoss (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => runningLoss start n +
      (if admissible (start+n) then lossThousandths (start+n) else 0)

private theorem runningLoss_sum (n : ℕ) :
    runningLoss 0 n =
      ∑ p ∈ Finset.range n, (if admissible p then lossThousandths p else 0) := by
  induction n with
  | zero => simp [runningLoss]
  | succ n ih =>
    simpa [runningLoss, Finset.sum_range_succ] using
      congrArg (fun t : ℕ => t + (if admissible n then lossThousandths n else 0)) ih

set_option maxRecDepth 18000 in
private theorem admissible_loss_numerator : runningLoss 0 2401 = 23255 := by
  decide +kernel

private theorem prime_loss_numerator :
    (∑ p ∈ (Finset.range 2401).filter Nat.Prime, lossThousandths p) ≤ 23255 := by
  calc
    _ ≤ ∑ p ∈ Finset.range 2401, (if admissible p then lossThousandths p else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p.Prime
      · simp [hp, prime_admissible p hp]
      · simp [hp]
    _ = runningLoss 0 2401 := (runningLoss_sum 2401).symm
    _ = _ := admissible_loss_numerator

/-- Stronger than the loss budget 25 used in the manuscript.
The finite calculation is an ordinary Lean kernel reduction. -/
theorem total_prime_label_loss (primes : Finset ℕ)
    (hs : ∀ p ∈ primes, p.Prime ∧ 23 ≤ p) :
    ∑ p ∈ primes, max (primeLabelLoss p) 0 ≤ 23.255 := by
  have hnum : ∑ p ∈ primes, lossThousandths p ≤ 23255 := by
    calc
      _ = ∑ p ∈ primes.filter (fun p => p < 2401), lossThousandths p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have hlarge : 2401 ≤ p := by simpa [hp] using hnot
        simp only [lossThousandths]
        split_ifs <;> omega
      _ ≤ ∑ p ∈ (Finset.range 2401).filter Nat.Prime, lossThousandths p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcut,(hs p hp').1⟩
        · intros; omega
      _ ≤ _ := prime_loss_numerator
  calc
    _ ≤ ∑ p ∈ primes, (lossThousandths p : ℝ) / 1000 :=
      Finset.sum_le_sum fun p hp => loss_le_thousandths p (hs p hp).2
    _ = (↑(∑ p ∈ primes, lossThousandths p) : ℝ) / 1000 := by
      rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ _ := by
      have hh : (↑(∑ p ∈ primes, lossThousandths p) : ℝ) ≤ 23255 := by exact_mod_cast hnum
      linarith

/-- Convert the prime-product logarithmic error to the label estimate
used by the Rosser prefix. Here `J` denotes the left endpoint of the
prime's label interval. -/
theorem label_from_prime_product (p J : ℝ) (hp : 2 < p) (hJ : 0 < J)
    (hprod : Real.log (Real.log p / J) ≤
      (0.44 * p ^ (-1/4 : ℝ) + 0.36 * p ^ (-1/2 : ℝ)) / Real.log p +
        0.0001 + 1/(p-2)) :
    0.9879 * Real.log p - max (primeLabelLoss p) 0 ≤ J := by
  have hlogp := Real.log_pos (show 1 < p by linarith)
  have hlogJ := Real.log_le_sub_one_of_pos (div_pos hJ hlogp)
  rw [Real.log_div hJ.ne' hlogp.ne'] at hlogJ
  rw [Real.log_div hlogp.ne' hJ.ne'] at hprod
  have h :
      1 - J / Real.log p ≤
      (0.44 * p ^ (-1/4 : ℝ) + 0.36 * p ^ (-1/2 : ℝ)) / Real.log p +
        0.0001 + 1/(p-2) := by linarith
  have hh := mul_le_mul_of_nonneg_right h hlogp.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hlogp.ne', add_mul, add_mul,
    div_mul_cancel₀ _ hlogp.ne'] at hh
  have hm : 0.44 * p ^ (-1/4 : ℝ) + 0.36 * p ^ (-1/2 : ℝ) +
      (1/(p-2))*Real.log p - 0.012*Real.log p ≤ max (primeLabelLoss p) 0 := by
    calc
      _ = primeLabelLoss p := by unfold primeLabelLoss; ring
      _ ≤ _ := le_max_left _ _
  linarith only [hh, hm]

/-- The large endpoint contributes less than one ten-thousandth
in equation (tail-prod). -/
theorem prime_product_endpoint_error (x : ℝ) (hx : 0 < x)
    (hlog : 409.4 ≤ Real.log x) :
    (0.48*x ^ (-1/4 : ℝ) + 0.36*x ^ (-1/2 : ℝ)) / Real.log x < 0.0001 := by
  have hx16 : (16:ℝ)^4 ≤ x := by
    by_contra! hh
    have hh' := Real.log_lt_log hx hh
    rw [Real.log_pow] at hh'
    have h16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    norm_num at hh' h16
    linarith
  have hh (e : ℝ) (he : e ≤ 0) : x ^ e ≤ (16:ℝ) ^ ((4:ℝ)*e) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 16),
      show (16:ℝ)^(4:ℝ) = (16:ℝ)^(4:ℕ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx16 he
  have hq := hh (-1/4) (by norm_num)
  have hs := hh (-1/2) (by norm_num)
  norm_num at hq hs
  apply (div_lt_iff₀ (by linarith : 0 < Real.log x)).2
  simp only [neg_div]
  linarith

/-- Starting exactly with the interval prime-product error (tail-prod),
the endpoint label is controlled by the explicit loss `R(p)`. The
positive real `product` denotes the reciprocal prime product in that
equation. -/
theorem label_from_interval_product (p x product : ℝ) (hp : 2 < p) (hx : 0 < x)
    (hlog : 409.4 ≤ Real.log x) (hpos : 0 < product)
    (hinterval : Real.log product - Real.log (Real.log x / Real.log p) ≤
      (0.44*p ^ (-1/4 : ℝ) + 0.36*p ^ (-1/2 : ℝ)) / Real.log p +
      (0.48*x ^ (-1/4 : ℝ) + 0.36*x ^ (-1/2 : ℝ)) / Real.log x + 1/(p-2)) :
    0.9879 * Real.log p - max (primeLabelLoss p) 0 ≤ Real.log x / product := by
  have hxlog : 0 < Real.log x := by linarith
  have hplog : 0 < Real.log p := Real.log_pos (by linarith)
  apply label_from_prime_product p (Real.log x / product) hp (div_pos hxlog hpos)
  rw [Real.log_div hplog.ne' (div_ne_zero hxlog.ne' hpos.ne'),
    Real.log_div hxlog.ne' hpos.ne']
  rw [Real.log_div hxlog.ne' hplog.ne'] at hinterval
  linarith [prime_product_endpoint_error x hx hlog]

/-- Combining the actual positive loss budget with a retained prefix
leaves only the per-prime endpoint lower bounds as analytic input. -/
theorem prime_modulus_support (primes : Finset ℕ) (label : ℕ → ℝ) (level : ℝ)
    (hs : ∀ p ∈ primes, p.Prime ∧ 23 ≤ p)
    (hlabel : ∀ p ∈ primes, 0.9879 * Real.log p - max (primeLabelLoss p) 0 ≤ label p)
    (hretain : ∑ p ∈ primes, label p ≤ level) :
    ∑ p ∈ primes, Real.log p ≤ (level + 25) / 0.9879 :=
  large_modulus_support primes label (fun p => primeLabelLoss p) level hlabel
    ((total_prime_label_loss primes hs).trans (by norm_num)) hretain

/-- Multiplying by the distinguished prime in the second branch does
not enlarge the common support estimate at the unreduced level. -/
theorem distinguished_prime_support (logLevel logPrime logModulus : ℝ)
    (hp : 0 ≤ logPrime)
    (h : logModulus ≤ (logLevel - logPrime + 25) / 0.9879 + 15.4) :
    logPrime + logModulus ≤ (logLevel + 25) / 0.9879 + 15.4 := by
  rw [divide_support_scale] at h ⊢
  linarith

/-- Exact small-prime cost in all three sieve branches. -/
theorem small_prime_support :
    Real.log (3 * 5 * 7 * 11 * 13 * 17 * 19) < 15.4 := by
  have hseries := Real.sum_le_exp_of_nonneg (x := (1.925 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hseries
  have hsmall : (6.852 : ℝ) ≤ Real.exp 1.925 := by linarith
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  calc
    (3 * 5 * 7 * 11 * 13 * 17 * 19 : ℝ) < 6.852 ^ 8 := by norm_num
    _ ≤ (Real.exp 1.925) ^ 8 := by gcongr
    _ = Real.exp 15.4 := by
      rw [← Real.exp_nat_mul]
      norm_num

private theorem log_4600_upper : Real.log 4600 < 8.44 := by
  have hseries := Real.sum_le_exp_of_nonneg (x := (2.11 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hseries
  have hsmall : (8.24 : ℝ) ≤ Real.exp 2.11 := by linarith
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4600)).2
  calc
    (4600 : ℝ) < 8.24 ^ 4 := by norm_num
    _ ≤ (Real.exp 2.11) ^ 4 := by gcongr
    _ = Real.exp 8.44 := by
      rw [← Real.exp_nat_mul]
      norm_num

/-- The two strict support inequalities for every real `L ≥ 4600`.
The common tangent bound `log L ≤ log 4600 + L/4600 - 1`
supplies their growth on the whole half-line. -/
theorem support_halfline (L : ℝ) (hL : 4600 ≤ L) :
    (0.4786 * L + 25) / 0.9879 + 15.4 < L / 2 - (7/2) * Real.log L - 1.2 ∧
    (0.474 * L + 25) / 0.9879 + 15.4 < L / 2 - 6 * Real.log L - 1.5 := by
  have hpos : 0 < L := by linarith
  have hlog := Real.log_le_sub_one_of_pos (x := L / 4600) (by positivity)
  rw [Real.log_div hpos.ne' (by norm_num)] at hlog
  constructor <;> rw [divide_support_scale] <;> linarith [log_4600_upper]

end ChenSections.UpperSupport
