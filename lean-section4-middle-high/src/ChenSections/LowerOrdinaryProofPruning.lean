import ChenSections.LowerOrdinaryProof

/-! Removing prime chains before character orthogonality. Each estimate
here concerns an actual finite Mangoldt sum. -/

namespace ChenSections.LowerOrdinaryProof

open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

theorem prime_dividing_primePower_is_root {p n : ℕ} (hp : p.Prime) (hn : IsPrimePow n)
    (hd : p ∣ n) : ∃ k : ℕ, n = p^k := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have h := hp.dvd_of_dvd_pow hd
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
  exact ⟨k,by rw [heq]⟩

theorem divisible_inputs_cost (S : Finset ℕ) {p N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hS : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S.filter (fun n => p ∣ n), mangoldtWeight N n) ≤ Real.log (N : ℝ) / 4 := by
  let T := S.filter (fun n => p ∣ n)
  have heq : (∑ n ∈ T.filter IsPrimePow, mangoldtWeight N n) = ∑ n ∈ T, mangoldtWeight N n := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro n hn hnot
    have hpow : ¬IsPrimePow n := fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩)
    simp [mangoldtWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  change (∑ n ∈ T, mangoldtWeight N n) ≤ _
  rw [← heq]
  apply prime_chain_bound _ hp hN.ne'
  intro n hn
  obtain ⟨hT,hpp⟩ := Finset.mem_filter.mp hn
  obtain ⟨hSn,hdiv⟩ := Finset.mem_filter.mp hT
  obtain ⟨k,hk⟩ := prime_dividing_primePower_is_root hp hpp hdiv
  exact ⟨k,hk,hS n hSn⟩

/-- For any contribution bounded above by the original quadratic weight,
discarding inputs sharing a factor with P loses at most #P log N / 4. -/
theorem restore_small_prime_chains {N : ℕ} (hN : 0 < N) (S P : Finset ℕ) (term : ℕ → ℝ)
    (hs : ∀ n ∈ S, n < N) (hp : ∀ p ∈ P, p.Prime)
    (ht : ∀ n ∈ S, term n ≤ mangoldtWeight N n) :
    (∑ n ∈ S, term n) ≤
      (∑ n ∈ S.filter (fun n => ∀ p ∈ P, ¬p ∣ n), term n) + P.card * (Real.log N / 4) := by
  classical
  have hpoint (n : ℕ) (hn : n ∈ S) : term n ≤
      (if ∀ p ∈ P, ¬p ∣ n then term n else 0) +
      ∑ p ∈ P, if p ∣ n then mangoldtWeight N n else 0 := by
    have hg := mangoldtWeight_nonneg (hs n hn)
    by_cases h : ∀ p ∈ P, ¬p ∣ n
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => by split <;> positivity)
    · rw [ite_eq_right h,zero_add]
      push Not at h
      obtain ⟨p,hp,hd⟩ := h
      have h₁ := Finset.single_le_sum
        (f := fun p : ℕ => if p ∣ n then mangoldtWeight N n else 0)
        (by intro q _; split <;> positivity) hp
      rw [ite_eq_left hd] at h₁
      exact (ht n hn).trans h₁
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _p ∈ P, Real.log (N : ℝ)/4 := by
      apply Finset.sum_le_sum
      intro p hpmem
      rw [← Finset.sum_filter]
      exact divisible_inputs_cost S (hp p hpmem) hN (fun n hn => (hs n hn).le)
    _ = _ := by simp

/-- The published 15-prime support gives the explicit restoration bound
for every real sieve progression. -/
theorem restore_ordinary_progression {N : ℕ} (hN : 0 < N) (d : ℕ) :
    siftedProgression N d ≤
      (∑ n ∈ (rawSurvivors N).filter (fun n => ∀ p ∈ LowerOrdinary.firstCellSievePrimes N, ¬p ∣ n),
        if d ∣ N-n then mangoldtWeight N n else 0) + 15 * (Real.log N / 4) := by
  classical
  have hcard : (LowerOrdinary.firstCellSievePrimes N).card ≤ 15 := by
    unfold LowerOrdinary.firstCellSievePrimes
    apply le_trans (Finset.card_le_card (Finset.filter_subset ..))
    rw [LowerOrdinary.small_odd_prime_list]
    decide
  have h := restore_small_prime_chains hN (rawSurvivors N) (LowerOrdinary.firstCellSievePrimes N)
    (fun n => if d ∣ N-n then mangoldtWeight N n else 0)
    (fun n hn => Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    (fun p hp => (LowerOrdinary.mem_firstCellSievePrimes.mp hp).1)
    (by intro n hn; split; exact le_rfl
        exact mangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard : ((LowerOrdinary.firstCellSievePrimes N).card : ℝ) ≤ 15)
    (by positivity)))

end
end ChenSections.LowerOrdinaryProof
