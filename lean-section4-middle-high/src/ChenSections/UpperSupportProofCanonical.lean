import ChenSections.UpperSupportProofAverage
import ChenSections.UpperSupportProofSmall
import ChenSections.UpperMassProofSample

namespace ChenSections.UpperSupportProof

open MeasureTheory UpperBranchWeights UpperBranchProof UpperMassProof
noncomputable section

def eligiblePrimes (N : ℕ) (x : ℝ) := (UpperProduct.primesBelow x).filter (fun p => ¬p ∣ N)

def largePrimesList (N : ℕ) (x : ℝ) : List ℕ :=
  ((eligiblePrimes N x).filter (fun p => 23 ≤ p)).sort (· ≥ ·)

def exactSmallPrimesList (N : ℕ) (x : ℝ) : List ℕ :=
  ((eligiblePrimes N x).filter (fun p => ¬23 ≤ p)).sort (· ≥ ·)

def canRow (N : ℕ) (x s : ℝ) (upper : Bool) : DivisorRow :=
  meanDivisorRow (allLabelLaw (sortedPrimes x).length (indexedDensity x))
    (fun sample => fullPasses (labelPasses (sampleLabel x sample) s)) upper
    (largePrimesList N x ++ exactSmallPrimesList N x)

theorem mem_eligible {N p : ℕ} {x : ℝ} :
    p ∈ eligiblePrimes N x ↔ (p.Prime ∧ (p:ℝ)<x) ∧ ¬p ∣ N := by
  simp [eligiblePrimes,UpperProduct.mem_primesBelow]

theorem mem_largeList {N p : ℕ} {x : ℝ} :
    p ∈ largePrimesList N x ↔ p ∈ eligiblePrimes N x ∧ 23 ≤ p := by simp [largePrimesList]

theorem mem_smallList {N p : ℕ} {x : ℝ} :
    p ∈ exactSmallPrimesList N x ↔ p ∈ eligiblePrimes N x ∧ p < 23 := by simp [exactSmallPrimesList]

theorem largeList_sort (N : ℕ) (x : ℝ) : (largePrimesList N x).Pairwise (· > ·) :=
  (Finset.sortedGT_sort _).pairwise

theorem largeList_primeInterval {N p : ℕ} {x : ℝ} (h : p ∈ largePrimesList N x) :
    p ∈ primeInterval 23 x := by
  obtain ⟨he,hp⟩ := mem_largeList.mp h
  obtain ⟨⟨hpr,hpx⟩,_⟩ := mem_eligible.mp he
  exact mem_primeInterval.mpr ⟨hpr,by exact_mod_cast hp,hpx⟩

theorem allList_mem {N p : ℕ} {x : ℝ} :
    p ∈ largePrimesList N x ++ exactSmallPrimesList N x ↔ p ∈ eligiblePrimes N x := by
  rw [List.mem_append,mem_largeList,mem_smallList]
  by_cases h : 23 ≤ p <;> simp [h,show (p<23) ↔ ¬23≤p by omega]

theorem allList_nodup (N : ℕ) (x : ℝ) : (largePrimesList N x ++ exactSmallPrimesList N x).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,?_⟩
  intro p hp q hq he
  subst q
  exact (Nat.not_lt_of_ge (mem_largeList.mp hp).2) (mem_smallList.mp hq).2

theorem smallList_smallPrimes {N p : ℕ} {x : ℝ} (hN : Even N)
    (hp : p ∈ exactSmallPrimesList N x) : p ∈ smallPrimes := by
  obtain ⟨he,hlt⟩ := mem_smallList.mp hp
  obtain ⟨⟨hpr,_⟩,hnd⟩ := mem_eligible.mp he
  have hne : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp hN)
  interval_cases p <;> norm_num [smallPrimes] at *

theorem full_test_measurable (x s : ℝ) (v : List ℕ) (p : ℕ) :
    MeasurableSet {sample | fullPasses (labelPasses (sampleLabel x sample) s) v p = true} := by
  by_cases h : p < 23
  · simp [fullPasses,h]
  · simpa only [fullPasses,ite_eq_right h] using measurableSet_labelPasses x s v p

theorem actual_law_prob (x : ℝ) :
    IsProbabilityMeasure (allLabelLaw (sortedPrimes x).length (indexedDensity x)) :=
  allLabelLaw_probability _ _ (fun i => (indexed_density_range x i).1)
    (fun i => (indexed_density_range x i).2)

private theorem product_on_list (ps : List ℕ) :
    UpperMass.sieveProduct primeDensity ps = (ps.map UpperProduct.sieveFactor).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [UpperMass.sieveProduct,UpperProduct.sieveFactor,primeDensity,ih]

theorem canRow_product (N : ℕ) (x : ℝ) :
    UpperMass.sieveProduct primeDensity (largePrimesList N x) *
      UpperMass.sieveProduct primeDensity (exactSmallPrimesList N x) = UpperProduct.sieveProduct N x := by
  rw [product_on_list, product_on_list]
  unfold largePrimesList exactSmallPrimesList
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),
    ← List.prod_toFinset _ (Finset.sort_nodup _ _)]
  simp only [Finset.sort_toFinset]
  exact Finset.prod_filter_mul_prod_filter_not _ (fun p => 23 ≤ p) _

theorem canRow_bounded (N : ℕ) (x s : ℝ) (upper : Bool) : (canRow N x s upper).bounded := by
  let := actual_law_prob x
  exact meanDivisorRow_bounded _ _ _ _

theorem canRow_pointwise (N : ℕ) (x s : ℝ) (n : ℕ) :
    (canRow N x s false).value n ≤ (if ∀ p ∈ eligiblePrimes N x, ¬p ∣ n then 1 else 0) ∧
    (if ∀ p ∈ eligiblePrimes N x, ¬p ∣ n then 1 else 0) ≤ (canRow N x s true).value n := by
  let := actual_law_prob x
  have hs := meanDivisorRow_sandwich (allLabelLaw (sortedPrimes x).length (indexedDensity x))
    _ (full_test_measurable x s)
    _ (allList_nodup N x) (fun p h => (mem_eligible.mp (allList_mem.mp h)).1.1) n
  have he : (∀ p ∈ largePrimesList N x ++ exactSmallPrimesList N x, ¬p ∣ n) ↔
      (∀ p ∈ eligiblePrimes N x, ¬p ∣ n) := by simp only [allList_mem]
  by_cases hf : ∀ p ∈ eligiblePrimes N x, ¬p ∣ n
  · simpa only [canRow,ite_eq_left hf,ite_eq_left (he.mpr hf)] using hs
  · simpa only [canRow,ite_eq_right hf,ite_eq_right (fun h => hf (he.mp h))] using hs

end
end ChenSections.UpperSupportProof
