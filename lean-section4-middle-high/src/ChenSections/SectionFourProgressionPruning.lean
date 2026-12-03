import ChenSections.LowerOrdinaryProofOuterPruning
import ChenSections.UpperProduct

namespace ChenSections.SectionFourProgression
open LowerOrdinaryProof
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt
noncomputable section

/-- A whole prime-power chain has Mangoldt mass at most log N. -/
theorem mangoldt_chain {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S.filter (fun n => p ∣ n), Λ n) ≤ Real.log N := by
  let T := S.filter (fun n => p ∣ n)
  have hzero : (∑ n ∈ T.filter IsPrimePow, Λ n) = ∑ n ∈ T, Λ n := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro n hn hnot
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩))
  have hsub : T.filter IsPrimePow ⊆ (p ^ Nat.log p N).divisors := by
    intro n hn
    obtain ⟨hT, hpow⟩ := Finset.mem_filter.mp hn
    obtain ⟨hSn,hd⟩ := Finset.mem_filter.mp hT
    obtain ⟨k,rfl⟩ := prime_dividing_primePower_is_root hp hpow hd
    exact Nat.mem_divisors.mpr
      ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hS _ hSn)), pow_ne_zero _ hp.ne_zero⟩
  change (∑ n ∈ T, Λ n) ≤ _
  rw [← hzero]
  calc
    _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p N))
      (by exact_mod_cast Nat.pow_log_le_self p hN.ne')

/-- Removing the union of roots costs at most one full Mangoldt chain per prime. -/
theorem pruning_loss {N : ℕ} (hN : 0 < N) (S P : Finset ℕ) (F : ℕ → ℂ)
    (hS : ∀ n ∈ S, n ≤ N) (hP : ∀ p ∈ P, p.Prime) (hF : ∀ n ∈ S, ‖F n‖ ≤ Λ n) :
    ‖(∑ n ∈ S, F n) - ∑ n ∈ S.filter (fun n => ∀ p ∈ P, ¬ p ∣ n), F n‖ ≤
      (P.card : ℝ)*Real.log N := by
  classical
  let T := S.filter (fun n => ¬ ∀ p ∈ P, ¬p ∣ n)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => ∀ p ∈ P, ¬ p ∣ n) F, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  have hpt (n : ℕ) (hn : n ∈ T) : ‖F n‖ ≤ ∑ p ∈ P, if p ∣ n then Λ n else 0 := by
    obtain ⟨hSn,h⟩ := Finset.mem_filter.mp hn
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    have hsingle := Finset.single_le_sum (f := fun r : ℕ => if r ∣ n then Λ n else 0)
      (by intro r _; split <;> positivity) hp
    exact (hF _ hSn).trans (by simpa only [if_pos hd] using hsingle)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_filter]
      exact mangoldt_chain hN (hP p hp) T (fun n hn => hS _ (Finset.mem_filter.mp hn).1)
    _ = _ := by simp

/-- For the run095 pilot, all primitive, original-level and pruning chains
combined cost at most (16 + 16 L/5)L. -/
theorem pruning_roots_cost {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (P : Finset ℕ)
    (hP : P.card ≤ 16) (hlevel : Real.log (M : ℝ) ≤ 3/5*Real.log (N : ℝ)) :
    (((N.primeFactors ∪ M.primeFactors) ∪ P).card : ℝ)*Real.log N ≤
      (16+(16/5)*Real.log N)*Real.log N := by
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN)))
  have hcard : (((N.primeFactors ∪ M.primeFactors) ∪ P).card : ℝ) ≤
      N.primeFactors.card + M.primeFactors.card + P.card := by
    exact_mod_cast (Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have hP' : (P.card : ℝ) ≤ 16 := by exact_mod_cast hP
  linarith [UpperProduct.primeFactors_card_le N hN, UpperProduct.primeFactors_card_le M hM]

end
end ChenSections.SectionFourProgression
