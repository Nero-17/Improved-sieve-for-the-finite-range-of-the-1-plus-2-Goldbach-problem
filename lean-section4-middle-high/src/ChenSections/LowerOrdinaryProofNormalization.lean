import ChenSections.LowerOrdinaryProofDeletion

/-! Changing the normalization from the retained prime list for N to
the full project row. -/

namespace ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

def survivalProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/((p : ℝ)-1))

private theorem survival_split (P S : Finset ℕ) (hS : S ⊆ P) :
    survivalProduct P = survivalProduct (P \ S) * survivalProduct S := by
  exact (Finset.prod_sdiff hS).symm

theorem survival_normalization_identity (P A H : Finset ℕ) (hA : A ⊆ P) (hH : H ⊆ P) :
    survivalProduct P * survivalProduct (H ∩ A) =
      survivalProduct A * survivalProduct H * survivalProduct ((P \ A) \ H) := by
  have hd : H \ A ⊆ P \ A := fun _ h => Finset.mem_sdiff.mpr ⟨hH (Finset.mem_sdiff.mp h).1,
    (Finset.mem_sdiff.mp h).2⟩
  have heq : (P \ A) \ (H \ A) = (P \ A) \ H := by
    ext p
    simp only [Finset.mem_sdiff]
    tauto
  have heqH : H \ (H ∩ A) = H \ A := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hH' := survival_split H (H ∩ A) Finset.inter_subset_left
  have hD := survival_split (P \ A) (H \ A) hd
  rw [heqH] at hH'
  rw [heq] at hD
  rw [survival_split P A hA,hH',hD]
  ring

/-- A constant or absolute remainder that contracts by each deleted
tail factor also contracts after changing the full V_N denominator.
Primes beyond the row play no role except through this normalization. -/
theorem normalized_row_deletion (P A H T : Finset ℕ) (hA : A ⊆ P) (hH : H ⊆ P)
    (hT : T ⊆ P) (hHT : Disjoint H T) (hp : ∀ p ∈ P, 2 < p) (F : Finset ℕ → ℝ)
    (hpos : 0 ≤ F (T ∩ A)) (hdrop : survivalProduct (T \ A)*F (T ∩ A) ≤ F T) :
    survivalProduct P * survivalProduct (H ∩ A) * F (T ∩ A) ≤
      survivalProduct A * survivalProduct H * F T := by
  have hs : T \ A ⊆ (P \ A) \ H := by
    intro p h
    obtain ⟨ht,ha⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hT ht,ha⟩,fun hh => Finset.disjoint_left.mp hHT hh ht⟩
  have hm : survivalProduct ((P \ A) \ H) ≤ survivalProduct (T \ A) :=
    LowerOrdinary.survival_product_subset _ _ hs (fun p h =>
      hp p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1)
  have hnon (U : Finset ℕ) (hU : U ⊆ P) : 0 ≤ survivalProduct U := by
    apply Finset.prod_nonneg
    intro p h
    have h' : (2 : ℝ) < p := by exact_mod_cast hp p (hU h)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  rw [survival_normalization_identity P A H hA hH, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hm hpos).trans hdrop)
    (mul_nonneg (hnon A hA) (hnon H hH))

theorem contract_retained_tail (T A : Finset ℕ) (hp : ∀ q ∈ T, 2 < q) (F : Finset ℕ → ℝ)
    (hstep : ∀ q ∈ T, ∀ X ⊆ T, q ∉ X → (1-1/((q : ℝ)-1))*F X ≤ F (insert q X)) :
    survivalProduct (T \ A)*F (T ∩ A) ≤ F T := by
  have heq : (T \ A) ∪ (T ∩ A) = T := by
    ext p
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hd : Disjoint (T \ A) (T ∩ A) := Finset.disjoint_left.mpr (fun _ h k =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2)
  have hg (q : ℕ) (h : q ∈ T \ A) : 1/((q : ℝ)-1) ≤ 1 := by
    have hb : (2 : ℝ) < q := by exact_mod_cast hp q (Finset.mem_sdiff.mp h).1
    exact (div_le_one (by linarith)).mpr (by linarith)
  have h := iterate_deletions (T ∩ A) (T \ A) hd _ hg F (fun q h X hX => hstep q
    (Finset.mem_sdiff.mp h).1 X (heq ▸ hX))
  simpa only [heq,survivalProduct] using h

end
end ChenSections.LowerOrdinaryProof
