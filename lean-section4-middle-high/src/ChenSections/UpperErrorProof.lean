import ChenSections.UpperErrors
import ChenSections.UpperProduct

namespace ChenSections.UpperErrorProof

/-- The primes parametrizing the ordinary sequence in Section 3. -/
def ordinaryPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N)

/-- The ordinary subsequence of modulus d, indexed by its prime p. -/
def progressionPrimes (N d : ℕ) : Finset ℕ :=
  (ordinaryPrimes N).filter (fun p => d ∣ N-p)

@[simp] theorem progressionPrimes_one (N : ℕ) :
    progressionPrimes N 1 = ordinaryPrimes N := by simp [progressionPrimes]

def fullPrimes (N : ℕ) : Finset ℕ := (Finset.range N).filter Nat.Prime

def fullProgressionPrimes (N d : ℕ) : Finset ℕ :=
  (fullPrimes N).filter (fun p => d ∣ N-p)

theorem progression_mem_iff {N d p : ℕ} :
    p ∈ fullProgressionPrimes N d ↔ p.Prime ∧ p < N ∧ p ≡ N [MOD d] := by
  simp only [fullProgressionPrimes, fullPrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hN,hp⟩,hd⟩
    exact ⟨hp,hN,(Nat.modEq_iff_dvd' hN.le).mpr hd⟩
  · rintro ⟨hp,hN,hd⟩
    exact ⟨⟨hN,hp⟩,(Nat.modEq_iff_dvd' hN.le).mp hd⟩

/-- Removing the primes dividing N costs at most ω(N) in any set of primes. -/
theorem deleted_prime_bound (s : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    (s.card : ℝ) - (s.filter (fun p => p.Coprime N)).card ≤ N.primeFactors.card := by
  have hs : s \ (s.filter (fun p => p.Coprime N)) ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hs,hnot⟩ := Finset.mem_sdiff.mp h
    have hprime := hp p hs
    have hn : ¬ p.Coprime N := fun hc => hnot (Finset.mem_filter.mpr ⟨hs,hc⟩)
    exact (Nat.mem_primeFactors_of_ne_zero hN).2 ⟨hprime,
      by simpa only [hprime.coprime_iff_not_dvd, not_not] using hn⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hcard
  have hle := Finset.card_le_card (Finset.filter_subset (fun p => p.Coprime N) s)
  have hcast : ((s.card - (s.filter (fun p => p.Coprime N)).card : ℕ) : ℝ) ≤
      N.primeFactors.card := by exact_mod_cast hcard
  rwa [Nat.cast_sub hle] at hcast

private theorem removed_ap (N d : ℕ) (hN : N ≠ 0) :
    |((progressionPrimes N d).card : ℝ) - (fullProgressionPrimes N d).card| ≤ N.primeFactors.card := by
  have heq : progressionPrimes N d =
      (fullProgressionPrimes N d).filter (fun p => p.Coprime N) := by
    ext p; simp [progressionPrimes,fullProgressionPrimes,ordinaryPrimes,fullPrimes]; tauto
  have hle := Finset.card_le_card (Finset.filter_subset (fun p => p.Coprime N) (fullProgressionPrimes N d))
  rw [heq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)),neg_sub]
  exact deleted_prime_bound _ hN (fun p h => (progression_mem_iff.mp h).1)

private theorem removed_all (N : ℕ) (hN : N ≠ 0) :
    |((ordinaryPrimes N).card : ℝ) - (fullPrimes N).card| ≤ N.primeFactors.card := by
  simpa [fullProgressionPrimes] using removed_ap N 1 hN

/-- Recentering an estimate about the full primes on the actual sequence used by the sieve. -/
theorem progression_recenter {N d : ℕ} (hN : N ≠ 0) (hd : 2 ≤ d.totient)
    (center processError primeError : ℝ)
    (hap : |((fullProgressionPrimes N d).card : ℝ) - center / d.totient| ≤ processError)
    (hp : |((fullPrimes N).card : ℝ) - center| ≤ primeError) :
    |((progressionPrimes N d).card : ℝ) - (ordinaryPrimes N).card / (d.totient : ℝ)| ≤
      processError + primeError/2 + 2*N.primeFactors.card := by
  have hφ : (2:ℝ) ≤ d.totient := by exact_mod_cast hd
  have hpos : (0:ℝ) < d.totient := by linarith
  have hω := removed_all N hN
  have hωd := removed_ap N d hN
  have he : 0 ≤ primeError := (abs_nonneg _).trans hp
  have ha : |((ordinaryPrimes N).card : ℝ) - center| ≤ N.primeFactors.card + primeError :=
    (abs_sub_le _ ((fullPrimes N).card : ℝ) _).trans (add_le_add hω hp)
  have hb : |((progressionPrimes N d).card : ℝ) - center/d.totient| ≤
      N.primeFactors.card + processError :=
    (abs_sub_le _ ((fullProgressionPrimes N d).card : ℝ) _).trans (add_le_add hωd hap)
  have hc : |center / d.totient - (ordinaryPrimes N).card / d.totient| ≤
      ((N.primeFactors.card : ℝ) + primeError)/2 := by
    rw [← sub_div,abs_div,abs_of_pos hpos,abs_sub_comm]
    exact (div_le_div_of_nonneg_right ha hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hφ)
  exact (abs_sub_le _ (center / d.totient) _).trans ((add_le_add hb hc).trans (by
    have := Nat.cast_nonneg (α := ℝ) N.primeFactors.card; linarith))

/-- Using an actual prime-count estimate centered at li(N), and an actual AP estimate
with the same center divided by φ(d), gives the claimed constant on the sieve sequence. -/
theorem ordinary_ap_from_prime_estimates {N d : ℕ} (hN : N ≠ 0) (hd : 2 ≤ d.totient)
    (hL : 4600 ≤ Real.log N) (li : ℝ)
    (hap : |((fullProgressionPrimes N d).card : ℝ) - li / d.totient| ≤
      UpperErrors.qPlus (Real.log N) * Real.sqrt N * Real.log N)
    (hpi : |((fullPrimes N).card : ℝ)-li| ≤ Real.sqrt N * Real.log N / (8*Real.pi)) :
    |((progressionPrimes N d).card : ℝ) - (ordinaryPrimes N).card / d.totient| ≤
      0.195 * Real.sqrt N * Real.log N := by
  have hlog : 0 < Real.log N := by linarith
  have hr : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hψ := UpperErrors.qPlus_upper_range (Real.log N) hL
  have hs : 1000 ≤ Real.sqrt N := by
    have h := UpperProduct.sqrt_above_log (N:ℝ) hr (by linarith)
    linarith
  have hcount := UpperProduct.primeFactors_card_le N hN
  have hterm : UpperErrors.qPlus (Real.log N) * Real.sqrt N * Real.log N ≤
      0.17 * Real.sqrt N * Real.log N := by gcongr
  have hpid : Real.sqrt N * Real.log N / (8*Real.pi) / 2 ≤
      Real.sqrt N * Real.log N / 48 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : 4 * Real.log N ≤ 0.004 * Real.sqrt N * Real.log N :=
    mul_le_mul_of_nonneg_right (by linarith) hlog.le
  refine (progression_recenter hN hd li _ _ hap hpi).trans ?_
  have hpos : 0 ≤ Real.sqrt N * Real.log N := by positivity
  linarith

end ChenSections.UpperErrorProof
