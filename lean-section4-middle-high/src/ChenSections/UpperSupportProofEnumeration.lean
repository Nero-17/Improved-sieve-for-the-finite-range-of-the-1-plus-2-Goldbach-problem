import ChenSections.UpperSupportProofModuli
import ChenSections.UpperLabels

namespace ChenSections.UpperSupportProof

noncomputable section

/-- All prime labels use the full prime set, including primes dividing
the even integer being sifted. Index zero is the largest prime. -/
def sortedPrimes (x : ℝ) : List ℕ := (primeInterval 23 x).sort (· ≥ ·)

def primeAt (x : ℝ) (i : ℕ) : ℕ :=
  if h : i < (sortedPrimes x).length then (sortedPrimes x)[i] else 3

def indexedDensity (x : ℝ) (i : ℕ) : ℝ := 1/((primeAt x i : ℝ)-1)

theorem primeAt_mem (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    primeAt x i ∈ primeInterval 23 x := by
  rw [primeAt,dite_eq_left hi]
  exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (l:=sortedPrimes x) hi)

theorem primeAt_descends (x : ℝ) (i j : ℕ)
    (hj : j < (sortedPrimes x).length) (hij : i < j) : primeAt x j < primeAt x i := by
  have hs : (sortedPrimes x).Pairwise (· > ·) := (primeInterval 23 x).sortedGT_sort.pairwise
  have hi := hij.trans hj
  simpa [primeAt,hi,hj] using (List.pairwise_iff_getElem.mp hs i j hi hj hij)

theorem primeAt_all (x : ℝ) (p : ℕ) (hp : p ∈ primeInterval 23 x) :
    ∃ i < (sortedPrimes x).length, primeAt x i = p := by
  have hm : p ∈ sortedPrimes x := by simpa [sortedPrimes] using hp
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i,hi,by simpa [primeAt,hi] using he⟩

theorem indexed_density_range (x : ℝ) (i : ℕ) :
    0 < indexedDensity x i ∧ indexedDensity x i < 1 := by
  by_cases hi : i < (sortedPrimes x).length
  · have hp := (mem_primeInterval.mp (primeAt_mem x i hi)).2.1
    unfold indexedDensity
    exact ⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
  · norm_num [indexedDensity,primeAt,hi]

theorem initial_prime_segment (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    (Finset.range (i+1)).image (primeAt x) = primeInterval (primeAt x i) x := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hpr,_,hpx⟩ := mem_primeInterval.mp (primeAt_mem x j (hji.trans_lt hi))
    refine mem_primeInterval.mpr ⟨hpr,?_,hpx⟩
    rcases lt_or_eq_of_le hji with h | rfl
    · exact_mod_cast (primeAt_descends x j i hi h).le
    · exact le_rfl
  · intro hp
    obtain ⟨hpp,hpi,hpx⟩ := mem_primeInterval.mp hp
    have hp23 := (mem_primeInterval.mp (primeAt_mem x i hi)).2.1.trans hpi
    obtain ⟨j,hj,rfl⟩ := primeAt_all x p (mem_primeInterval.mpr ⟨hpp,hp23,hpx⟩)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_,rfl⟩
    by_contra! h
    have hij : i < j := by omega
    have hlt : (primeAt x j : ℝ) < primeAt x i := by
      exact_mod_cast primeAt_descends x i j hj hij
    linarith

theorem indexed_endpoint_eq_product (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    UpperLabels.endpoint (indexedDensity x) (i+1) =
      ∏ p ∈ primeInterval (primeAt x i) x, UpperProduct.sieveFactor p := by
  have hE (k : ℕ) : UpperLabels.endpoint (indexedDensity x) k =
      ∏ j ∈ Finset.range k, UpperProduct.sieveFactor (primeAt x j) := by
    induction k with
    | zero => simp [UpperLabels.endpoint]
    | succ k ih =>
      simp [UpperLabels.endpoint,Finset.prod_range_succ,ih,indexedDensity,
        UpperProduct.sieveFactor,mul_comm]
  rw [hE, ← initial_prime_segment x i hi, Finset.prod_image]
  intro a ha b hb he
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hba
  · exact (primeAt_descends x a b (by omega) hab).ne he.symm
  · exact (primeAt_descends x b a (by omega) hba).ne he

theorem indexed_endpoint_eq_label (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    UpperLabels.endpoint (indexedDensity x) (i+1) * Real.log x =
      primeLabelLeft x (primeAt x i) := by
  rw [indexed_endpoint_eq_product x i hi]
  unfold primeLabelLeft reciprocalPrimeProduct
  rw [Finset.prod_inv_distrib]
  simp [div_eq_mul_inv,mul_comm]

theorem indexed_endpoint_eq_right (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length) :
    UpperLabels.endpoint (indexedDensity x) i * Real.log x = primeLabelRight x (primeAt x i) := by
  rw [primeLabelRight, ← indexed_endpoint_eq_label x i hi, UpperLabels.endpoint]
  have h : 0 < UpperProduct.sieveFactor (primeAt x i) :=
    sub_pos.mpr (indexed_density_range x i).2
  change _ = UpperLabels.endpoint (indexedDensity x) i *
      UpperProduct.sieveFactor (primeAt x i) * Real.log x / UpperProduct.sieveFactor (primeAt x i)
  field_simp [h.ne']

theorem indexed_window_iff (x : ℝ) (i : ℕ) (hi : i < (sortedPrimes x).length)
    (hx : 1 < x) (t : ℝ) :
    t ∈ UpperLabels.window (indexedDensity x) i ↔
      t * Real.log x ∈ Set.Ioc (primeLabelLeft x (primeAt x i)) (primeLabelRight x (primeAt x i)) := by
  rw [← indexed_endpoint_eq_label x i hi, ← indexed_endpoint_eq_right x i hi]
  simp only [UpperLabels.window,Set.mem_Ioc,mul_lt_mul_iff_left₀ (Real.log_pos hx),
    mul_le_mul_iff_left₀ (Real.log_pos hx)]

/-- Deleting primes dividing N decreases the reciprocal Euler product.
Thus the coefficient in a normalized rejected prefix is bounded by
the reciprocal endpoint used by the probability integral. -/
theorem eligible_product_le_endpoint (N : ℕ) (x : ℝ) (i : ℕ)
    (hi : i < (sortedPrimes x).length) :
    (∏ p ∈ (primeInterval (primeAt x i) x).filter (fun p => ¬p ∣ N),
      (UpperProduct.sieveFactor p)⁻¹) ≤ (UpperLabels.endpoint (indexedDensity x) (i+1))⁻¹ := by
  rw [indexed_endpoint_eq_product x i hi, ← Finset.prod_inv_distrib]
  have hp23 := (mem_primeInterval.mp (primeAt_mem x i hi)).2.1
  have hpos (p : ℕ) (hp : p ∈ primeInterval (primeAt x i) x) :
      0 < UpperProduct.sieveFactor p := strict_factor_pos p (by linarith [(mem_primeInterval.mp hp).2.1])
  apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
  · intro p hp
    exact (inv_pos.mpr (hpos p (Finset.mem_filter.mp hp).1)).le
  · intro p hp _
    rw [← one_div]
    apply (le_div_iff₀ (hpos p hp)).2
    have hp2 : (2:ℝ) < p := by linarith [(mem_primeInterval.mp hp).2.1]
    unfold UpperProduct.sieveFactor
    have : 0 ≤ 1/((p:ℝ)-1) := one_div_nonneg.mpr (by linarith)
    linarith

theorem eligible_prefix_weight_le (N : ℕ) (x : ℝ) (n : ℕ) (a : Fin (n+1) → ℕ)
    (hi : a (Fin.last n) < (sortedPrimes x).length) :
    (∏ k, indexedDensity x (a k)) *
      (∏ p ∈ (primeInterval (primeAt x (a (Fin.last n))) x).filter (fun p => ¬p ∣ N),
        (UpperProduct.sieveFactor p)⁻¹) ≤
      (∏ k, indexedDensity x (a k)) / UpperLabels.endpoint (indexedDensity x) (a (Fin.last n)+1) := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (eligible_product_le_endpoint N x _ hi)
    (Finset.prod_nonneg (fun k _ => (indexed_density_range x (a k)).1.le))

end
end ChenSections.UpperSupportProof
