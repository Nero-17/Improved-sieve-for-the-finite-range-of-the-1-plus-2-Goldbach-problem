import ChenSections.UpperSupportProofInputs
import ChenSections.UpperProduct
import ChenSections.UpperSupport

namespace ChenSections.UpperSupportProof

noncomputable section

def weightedMangoldt (u v : ℝ) : ℝ :=
  ∑ n ∈ integerInterval u v, ArithmeticFunction.vonMangoldt n / ((n:ℝ) * Real.log n)

def reciprocalPrimeProduct (u v : ℝ) : ℝ :=
  ∏ p ∈ primeInterval u v, (UpperProduct.sieveFactor p)⁻¹

theorem strict_factor_pos (p : ℕ) (hp : 2 < (p:ℝ)) :
    0 < UpperProduct.sieveFactor p := by
  unfold UpperProduct.sieveFactor
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).2 (by linarith)

theorem reciprocalPrimeProduct_pos (u v : ℝ) (hu : 2 < u) :
    0 < reciprocalPrimeProduct u v := by
  unfold reciprocalPrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (strict_factor_pos p (hu.trans_le (mem_primeInterval.mp hp).2.1))

theorem prime_harmonic_le_mangoldt (u v : ℝ) (hu : 2 < u) :
    (∑ p ∈ primeInterval u v, 1/(p:ℝ)) ≤ weightedMangoldt u v := by
  calc
    _ = ∑ p ∈ primeInterval u v, ArithmeticFunction.vonMangoldt p /
        ((p:ℝ) * Real.log p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hm := mem_primeInterval.mp hp
      have hp1 : (1:ℝ) < p := by linarith [hm.2.1]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hm.1]
      field_simp [(Real.log_pos hp1).ne', (show (p:ℝ) ≠ 0 by linarith)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn _
      have hn1 : (1:ℝ) ≤ n := by linarith [(mem_integerInterval.mp hn).1]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (by positivity) (Real.log_nonneg hn1))

/-- For any finite set of odd integers, the reciprocal corrections
telescope along the progression of spacing two. -/
theorem odd_reciprocal_correction (s : Finset ℕ) :
    ∀ u : ℝ, 2 < u → (∀ p ∈ s, Odd p ∧ u ≤ (p:ℝ)) →
      (∑ p ∈ s, (1 / ((p:ℝ)-2) - 1/(p:ℝ))) ≤ 1/(u-2) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu hs
    rcases s.eq_empty_or_nonempty with he | hn
    · simpa [he] using (one_div_nonneg.mpr (show 0 ≤ u-2 by linarith))
    let p := s.min' hn
    have hp : p ∈ s := Finset.min'_mem _ _
    have hp2 := (hs p hp).2
    have hrest := ih (s.erase p) (Finset.erase_ssubset hp) ((p:ℝ)+2) (by linarith)
      (by
        intro q hq
        have ⟨hnq,hqs⟩ := Finset.mem_erase.mp hq
        refine ⟨(hs q hqs).1,?_⟩
        have hmin : p ≤ q := Finset.min'_le _ _ hqs
        obtain ⟨a,ha⟩ := (hs p hp).1
        obtain ⟨b,hb⟩ := (hs q hqs).1
        exact_mod_cast (show p+2 ≤ q by omega))
    rw [← Finset.sum_erase_add _ _ hp]
    rw [show (p:ℝ)+2-2=p by ring] at hrest
    have hrec : 1 / ((p:ℝ)-2) ≤ 1 / (u-2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

theorem log_reciprocal_sieve_factor (p : ℕ) (hp : 2 < (p:ℝ)) :
    Real.log (UpperProduct.sieveFactor p)⁻¹ ≤ 1 / ((p:ℝ)-2) := by
  have he : (UpperProduct.sieveFactor p)⁻¹ = 1 + 1 / ((p:ℝ)-2) := by
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hp2 : (p:ℝ)-2 ≠ 0 := by linarith
    unfold UpperProduct.sieveFactor
    rw [show 1 - 1 / ((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) by
      field_simp [hp1]; ring, inv_div]
    field_simp [hp2]
    ring
  rw [he]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/((p:ℝ)-2) by positivity)
  linarith

/-- Passage from a half-open von Mangoldt harmonic sum to the actual
reciprocal prime product, with no hypothesis on prime powers. -/
theorem prime_product_from_mangoldt (u v : ℝ) (hu : 23 ≤ u)
    (h : weightedMangoldt u v - Real.log (Real.log v / Real.log u) ≤
      harmonicErrorBudget u v) :
    Real.log (reciprocalPrimeProduct u v) - Real.log (Real.log v / Real.log u) ≤
      harmonicErrorBudget u v + 1 / (u-2) := by
  have hu2 : 2 < u := by linarith
  have hpair : ∀ p ∈ primeInterval u v, Odd p ∧ u ≤ (p:ℝ) := by
    intro p hp
    have hm := mem_primeInterval.mp hp
    have hp2 : (2:ℝ) < p := hu2.trans_le hm.2.1
    exact ⟨hm.1.odd_of_ne_two (by exact_mod_cast (ne_of_gt hp2)),hm.2.1⟩
  have htel := odd_reciprocal_correction (primeInterval u v) u hu2 hpair
  have hlog : Real.log (reciprocalPrimeProduct u v) ≤
      (∑ p ∈ primeInterval u v, 1/(p:ℝ)) +
      ∑ p ∈ primeInterval u v, (1/((p:ℝ)-2) - 1/(p:ℝ)) := by
    unfold reciprocalPrimeProduct
    rw [Real.log_prod (fun p hp => (inv_pos.mpr (strict_factor_pos p
      (hu2.trans_le (hpair p hp).2))).ne'), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    linarith [log_reciprocal_sieve_factor p (hu2.trans_le (hpair p hp).2)]
  linarith [prime_harmonic_le_mangoldt u v hu2]

end
end ChenSections.UpperSupportProof
