import ChenSections.LowerOrdinaryProofCenter

/-! The upper progression split into its single principal contribution
and the absolute errors of the empty, singleton and double tail conductors. -/

namespace ChenSections.LowerOrdinaryProof

open scoped BigOperators Classical
noncomputable section

def upperPolynomial (T : Finset ℕ) (F : Finset ℕ → ℂ) : ℂ :=
  quadraticUpper T primeDensity * F ∅ +
    (∑ p ∈ T, ((∑ r ∈ T, primeDensity r)-primeDensity p-1)*F {p}) +
    (∑ p ∈ T, ∑ q ∈ T.erase p, F {p,q})/2

def upperAbsolute (T : Finset ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ‖quadraticUpper T primeDensity‖*F ∅ +
    (∑ p ∈ T, ‖(∑ r ∈ T, primeDensity r)-primeDensity p-1‖*F {p}) +
    (∑ p ∈ T, ∑ q ∈ T.erase p, F {p,q})/2

theorem upper_polynomial_norm (T : Finset ℕ) (F : Finset ℕ → ℂ) :
    ‖upperPolynomial T F‖ ≤ upperAbsolute T (fun E => ‖F E‖) := by
  unfold upperPolynomial upperAbsolute
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply add_le_add le_rfl
    apply (norm_sum_le _ _).trans_eq
    simp only [norm_mul]
  · rw [norm_div,Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => norm_sum_le _ _))

theorem upper_absolute_mono (T : Finset ℕ) (F G : Finset ℕ → ℝ)
    (h : ∀ E ⊆ T, F E ≤ G E) : upperAbsolute T F ≤ upperAbsolute T G := by
  unfold upperAbsolute
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h ∅ (Finset.empty_subset T)) (norm_nonneg _))
    (Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (h {p} (Finset.singleton_subset_iff.mpr hp))
      (norm_nonneg _)))) (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p hp =>
        Finset.sum_le_sum (fun q hq => h {p,q} ?_))) (by norm_num))
  exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hq).2⟩

theorem upper_polynomial_centered {v : ℕ} [NeZero v] (N : ℕ) (H T : Finset ℕ)
    (hpr : ∀ p ∈ H ∪ T, Nat.Prime p) (hv : v.Coprime (∏ p ∈ H ∪ T, p)) :
    upperPolynomial T (headMoment N v H) =
      quadraticUpper T primeDensity * (((N : ℂ)/6)/(v.totient : ℂ)*∏ p ∈ H, (1-primeDensity p)) +
        upperPolynomial T (centeredHeadMoment N v H) := by
  have hcen (E : Finset ℕ) (hE : E ⊆ T) :=
    centered_head_identity N H E (fun p hp => hpr p (Finset.union_subset_union_right hE hp))
      (Nat.coprime_prod_right_iff.mpr (fun p hp =>
        Nat.coprime_prod_right_iff.mp hv p (Finset.union_subset_union_right hE hp)))
  have he := hcen ∅ (Finset.empty_subset T)
  simp only [ite_true] at he
  have hsingle (p : ℕ) (hp : p ∈ T) : headMoment N v H {p} = centeredHeadMoment N v H {p} := by
    simpa using hcen {p} (Finset.singleton_subset_iff.mpr hp)
  have hpair (p q : ℕ) (hp : p ∈ T) (hq : q ∈ T.erase p) :
      headMoment N v H {p,q} = centeredHeadMoment N v H {p,q} := by
    simpa using hcen {p,q} (Finset.insert_subset_iff.mpr ⟨hp,
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hq).2⟩)
  unfold upperPolynomial
  rw [he,Finset.sum_congr rfl (fun p hp => congrArg
    (fun x : ℂ => ((∑ r ∈ T, primeDensity r)-primeDensity p-1)*x) (hsingle p hp)),
    Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => hpair p q hp hq))]
  ring

/-- The principal term has the manuscript coefficient and the remaining
charges are genuine averaged-character errors for each tail conductor. -/
theorem progression_mixed_bound {N v : ℕ} [NeZero v] (hN : 0 < N) (hNv : N.Coprime v)
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) (hd : Disjoint H T)
    (hv : v.Coprime (∏ p ∈ H ∪ T, p)) :
    siftedProgression N v ≤
      (quadraticUpper T primeDensity * (((N : ℂ)/6)/(v.totient : ℂ)*∏ p ∈ H, (1-primeDensity p))).re +
        upperAbsolute T (fun E => ‖centeredHeadMoment N v H E‖) + 15*(Real.log N/4) := by
  have h := upper_progression_moment hN hNv H T hH hT hd hv
  change _ ≤ (upperPolynomial T (headMoment N v H)).re + _ at h
  have hp (p : ℕ) (h : p ∈ H ∪ T) := (LowerOrdinary.mem_firstCellSievePrimes.mp
    (Finset.union_subset hH hT h)).1
  rw [upper_polynomial_centered N H T hp hv,Complex.add_re] at h
  exact h.trans (add_le_add (add_le_add le_rfl ((Complex.re_le_norm _).trans
    (upper_polynomial_norm T (centeredHeadMoment N v H)))) le_rfl)

end
end ChenSections.LowerOrdinaryProof
