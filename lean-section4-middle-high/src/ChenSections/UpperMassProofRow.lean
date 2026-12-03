import ChenSections.UpperMassProofActual
import ChenSections.UpperSupportProofCanonical
import ChenSections.UpperSupportProofRowMass

/-! The averaged divisor-row mass, with every eligible prime below 23
expanded exactly. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory UpperSupportProof

private theorem primeSieveProduct_nonneg (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    0 ≤ UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => exact zero_le_one
  | cons p ps ih =>
    apply mul_nonneg _ (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hp p List.mem_cons_self).two_le
    unfold primeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

theorem canRow_mass_integral (N : ℕ) (x s : ℝ) (upper : Bool) :
    (canRow N x s upper).mass =
      (∫ sample, (if upper then
        (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s)
          (largePrimesList N x) []).1 else
        (UpperMass.rosserMass primeDensity (labelPasses (sampleLabel x sample) s)
          (largePrimesList N x) []).2)
        ∂allLabelLaw (sortedPrimes x).length (indexedDensity x)) *
      UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x) := by
  let := actual_law_prob x
  unfold canRow
  rw [meanDivisorRow_mass _ _ (full_test_measurable x s) _ _ (allList_nodup N x)
    (fun _ h => (mem_eligible.mp (allList_mem.mp h)).1.1)]
  simp_rw [full_rosser_mass _ _ (largePrimesList N x) (exactSmallPrimesList N x) []
    (fun _ h => (mem_largeList.mp h).2) (fun _ h => (mem_smallList.mp h).2)]
  cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true,integral_mul_const]

/-- The upper row contains the averaged signed coefficients on the actual
squarefree moduli. Its `mass` is the sum of coefficient/totient. -/
theorem actualMeanRow_upper_mass (N : ℕ) (x s : ℝ) (hs : 1 ≤ s) :
    (canRow N x s true).mass ≤ UpperProduct.sieveProduct N x * upperFunction s := by
  rw [canRow_mass_integral,← canRow_product]
  simp only [ite_true]
  have h := actualUpperMass x s (largePrimesList N x) (largeList_sort N x)
    (fun _ h => largeList_primeInterval h) hs
  have hp := primeSieveProduct_nonneg (exactSmallPrimesList N x)
    (fun _ h => (mem_eligible.mp (mem_smallList.mp h).1).1.1)
  linarith only [mul_le_mul_of_nonneg_right h hp, mul_right_comm
    (UpperMass.sieveProduct primeDensity (largePrimesList N x)) (upperFunction s)
    (UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x))]

/-- The lower row includes the same full set of eligible small primes. -/
theorem actualMeanRow_lower_mass (N : ℕ) (x s : ℝ) (hs : 2 ≤ s) :
    UpperProduct.sieveProduct N x * lowerFunction s ≤ (canRow N x s false).mass := by
  rw [canRow_mass_integral,← canRow_product]
  simp only [Bool.false_eq_true,ite_false]
  have h := actualLowerMass x s (largePrimesList N x) (largeList_sort N x)
    (fun _ h => largeList_primeInterval h) hs
  have hp := primeSieveProduct_nonneg (exactSmallPrimesList N x)
    (fun _ h => (mem_eligible.mp (mem_smallList.mp h).1).1.1)
  linarith only [mul_le_mul_of_nonneg_right h hp, mul_right_comm
    (UpperMass.sieveProduct primeDensity (largePrimesList N x)) (lowerFunction s)
    (UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x))]

theorem normalizedProduct_pos (N : ℕ) (x : ℝ) (hN : Even N) :
    0 < UpperProduct.sieveProduct N x := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨⟨hpr,_⟩,hnd⟩ := mem_eligible.mp hp
  have hne : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp hN)
  exact strict_factor_pos p (by exact_mod_cast (lt_of_le_of_ne hpr.two_le hne.symm))

theorem actualNormalized_upper_mass (N : ℕ) (x s : ℝ) (hN : Even N) (hs : 1 ≤ s) :
    (canRow N x s true).mass / UpperProduct.sieveProduct N x ≤ upperFunction s := by
  apply (div_le_iff₀ (normalizedProduct_pos N x hN)).mpr
  simpa only [mul_comm (upperFunction s)] using actualMeanRow_upper_mass N x s hs

theorem actualNormalized_lower_mass (N : ℕ) (x s : ℝ) (hN : Even N) (hs : 2 ≤ s) :
    lowerFunction s ≤ (canRow N x s false).mass / UpperProduct.sieveProduct N x := by
  apply (le_div_iff₀ (normalizedProduct_pos N x hN)).mpr
  simpa only [mul_comm (lowerFunction s)] using actualMeanRow_lower_mass N x s hs

end
end ChenSections.UpperMassProof
