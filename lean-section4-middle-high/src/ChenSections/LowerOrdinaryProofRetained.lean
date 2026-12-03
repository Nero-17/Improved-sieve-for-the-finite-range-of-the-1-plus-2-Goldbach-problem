import ChenSections.LowerOrdinaryProofReducedUpper

/-! Compare the true N-dependent row against the full head and tail
lists, for the principal coefficient and the logarithmic character cost. -/

namespace ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

theorem density_range {p : ℕ} (hp : 2 < p) : 0 ≤ realDensity p ∧ realDensity p < 1 := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  unfold realDensity
  exact ⟨div_nonneg zero_le_one (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem survival_pos (S : Finset ℕ) (hp : ∀ p ∈ S, 2 < p) : 0 < survivalProduct S :=
  Finset.prod_pos fun p h => sub_pos.mpr (density_range (hp p h)).2

theorem trivial_coefficient_pos (T : Finset ℕ) (hp : ∀ p ∈ T, 2 < p)
    (hsum : (∑ p ∈ T, realDensity p) ≤ 1) : 0 ≤ secondOrderCoefficient T ∅ realDensity := by
  have hle (p : ℕ) (h : p ∈ T) : realDensity p ≤ ∑ q ∈ T, realDensity q :=
    Finset.single_le_sum (fun q hq => (density_range (hp q hq)).1) h
  have hsq : (∑ p ∈ T, (realDensity p)^2) ≤ (∑ p ∈ T, realDensity p)^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p h
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hle p h) (density_range (hp p h)).1
  simp only [secondOrderCoefficient,ite_true]
  linarith

theorem remainder_cost_mono {q j : ℕ} (T : Finset ℕ) {H H' : Finset ℕ} (hH : H ⊆ H')
    (hpH : ∀ p ∈ H', 2 < p) (hpT : ∀ p ∈ T, 2 < p) : rowRemainder q j H T ≤ rowRemainder q j H' T := by
  unfold rowRemainder conductorAmplitude
  apply Finset.sum_le_sum
  intro E hE
  have hpr (p : ℕ) (h : p ∈ E) := hpT p (Finset.mem_powerset.mp hE h)
  apply mul_le_mul_of_nonneg_left (row_cost_mono hH (Finset.Subset.refl E)
    (fun p h => le_of_lt (lt_trans (by decide) (hpH p h)))
    (fun p h => le_of_lt (lt_trans (by decide) (hpr p h))))
  exact mul_nonneg (abs_nonneg _) (survival_pos E hpr).le

theorem principal_retained_bound (P A H T : Finset ℕ) (hA : A ⊆ P) (hH : H ⊆ P)
    (hT : T ⊆ P) (hd : Disjoint H T) (hp : ∀ p ∈ P, 2 < p) (hsum : (∑ p ∈ T, realDensity p) ≤ 1) :
    survivalProduct P * survivalProduct (H ∩ A) * secondOrderCoefficient (T ∩ A) ∅ realDensity ≤
      survivalProduct A * survivalProduct H * secondOrderCoefficient T ∅ realDensity := by
  have ht (p : ℕ) (h : p ∈ T) := hp p (hT h)
  have hta (p : ℕ) (h : p ∈ T ∩ A) := ht p (Finset.mem_inter.mp h).1
  have hden := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left (s₂ := A))
    (fun p h _ => (density_range (ht p h)).1)).trans hsum
  refine normalized_row_deletion P A H T hA hH hT hd hp (fun Z => secondOrderCoefficient Z ∅ realDensity)
    (trivial_coefficient_pos _ hta hden) ?_
  apply contract_retained_tail T A ht (fun Z => secondOrderCoefficient Z ∅ realDensity)
  intro p hpT X hx hpx
  apply principal_coefficient_deletion X hpx
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl|hr
  · exact (density_range (ht _ hpT)).1
  · exact (density_range (ht _ (hx hr))).1

theorem remainder_retained_bound {q j : ℕ} (hq : 59 ≤ q) (hj : 1 ≤ j)
    (P A H T : Finset ℕ) (hA : A ⊆ P) (hH : H ⊆ P)
    (hT : T ⊆ P) (hd : Disjoint H T) (hp : ∀ p ∈ P, 2 < p) :
    survivalProduct P * survivalProduct (H ∩ A) * ((2 : ℝ)^(H ∩ A).card * rowRemainder q j (H ∩ A) (T ∩ A)) ≤
      survivalProduct A * survivalProduct H * ((2 : ℝ)^H.card * rowRemainder q j H T) := by
  have ht (p : ℕ) (h : p ∈ T) := hp p (hT h)
  have hh (p : ℕ) (h : p ∈ H) := hp p (hH h)
  have hh₁ (p : ℕ) (h : p ∈ H) : 1 ≤ p := by have := hh p h; omega
  have hRpos : 0 ≤ rowRemainder q j H (T ∩ A) := by
    apply Finset.sum_nonneg
    intro E hE
    have hpr (p : ℕ) (h : p ∈ E) := ht p (Finset.mem_inter.mp (Finset.mem_powerset.mp hE h)).1
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (survival_pos E hpr).le)
      (row_cost_positive hq hj H E hh₁ (fun p h => by have := hpr p h; omega))
  have hdrop := normalized_row_deletion P A H T hA hH hT hd hp (rowRemainder q j H) hRpos (by
    apply contract_retained_tail T A ht
    intro p hpT X hx hpx
    apply quadratic_amplitude_deletion X hpx realDensity
    · intro r hr
      have hrT : r ∈ T := (Finset.insert_subset_iff.mpr ⟨hpT,hx⟩) hr
      exact ⟨(density_range (ht _ hrT)).1,(density_range (ht _ hrT)).2.le⟩
    · intro E hE
      have hpr (r : ℕ) (hr : r ∈ insert p E) : 1 ≤ r := by
        have hz : r ∈ T := (Finset.insert_subset_iff.mpr ⟨hpT,hE.trans hx⟩) hr
        have := ht _ hz
        omega
      exact ⟨row_cost_positive hq hj H E hh₁ (fun r h => hpr r (Finset.mem_insert_of_mem h)),
        row_cost_mono (Finset.Subset.refl H) (Finset.subset_insert p E) hh₁ hpr⟩)
  have hcoeff := remainder_cost_mono (q := q) (j := j) (T ∩ A) (Finset.inter_subset_left (s₂ := A)) hh
    (fun p h => ht p (Finset.mem_inter.mp h).1)
  have hf : (2 : ℝ)^(H ∩ A).card ≤ (2 : ℝ)^H.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.inter_subset_left)
  have hpP := (survival_pos P hp).le
  have hpH := (survival_pos (H ∩ A) (fun p h => hh p (Finset.mem_inter.mp h).1)).le
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff (by positivity : (0:ℝ) ≤ 2^(H ∩ A).card))
    (mul_nonneg hpP hpH)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hRpos) (mul_nonneg hpP hpH)
  have h₃ := mul_le_mul_of_nonneg_left hdrop (show (0:ℝ) ≤ 2^H.card by positivity)
  linarith only [h₁,h₂,h₃]

end
end ChenSections.LowerOrdinaryProof
