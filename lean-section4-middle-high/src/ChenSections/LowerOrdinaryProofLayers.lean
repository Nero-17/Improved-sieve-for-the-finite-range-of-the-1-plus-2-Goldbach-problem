import ChenSections.LowerOrdinaryProofCharacters

/-! Convert the unordered conductor subsets into the singleton and
ordered-pair summations used by the pointwise upper sieve. -/

namespace ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

theorem singleton_layer (T : Finset ℕ) (F : Finset ℕ → ℝ) :
    (∑ E ∈ T.powerset, if E.card=1 then F E else 0) = ∑ p ∈ T, F {p} := by
  rw [← Finset.sum_filter]
  have he : T.powerset.filter (fun E => E.card=1) = T.powersetCard 1 := by
    ext E
    simp
  rw [he,Finset.powersetCard_one,Finset.sum_map]
  rfl

private theorem insert_single_layer (T : Finset ℕ) (p : ℕ) (hp : p ∉ T) (F : Finset ℕ → ℝ) :
    (∑ E ∈ T.powerset, if (insert p E).card = 2 then F (insert p E) else 0) =
      ∑ q ∈ T, F {p,q} := by
  rw [← singleton_layer T (fun E => F (insert p E))]
  apply Finset.sum_congr rfl
  intro E hE
  have hn : p ∉ E := fun h => hp ((Finset.mem_powerset.mp hE) h)
  rw [Finset.card_insert_of_notMem hn]
  have his : E.card+1=2 ↔ E.card=1 := by omega
  simp only [his]

theorem ordered_pair_insert (T : Finset ℕ) {a : ℕ} (ha : a ∉ T) (F : Finset ℕ → ℝ) :
    (∑ p ∈ insert a T, ∑ q ∈ (insert a T).erase p, F {p,q}) =
      (∑ p ∈ T, ∑ q ∈ T.erase p, F {p,q}) + 2*(∑ p ∈ T, F {a,p}) := by
  have hs (p : ℕ) (hp : p ∈ T) :
      (∑ q ∈ (insert a T).erase p, F {p,q}) = F {a,p} + ∑ q ∈ T.erase p, F {p,q} := by
    have hn : a ≠ p := fun h => ha (h ▸ hp)
    have hf : (insert a T).erase p = insert a (T.erase p) := by
      ext q
      by_cases he : q=a
      · subst q
        simp [hn]
      · simp [he,Finset.mem_erase]
    rw [hf,Finset.sum_insert (fun h => ha (Finset.mem_erase.mp h).2),Finset.pair_comm p a]
  rw [Finset.sum_insert ha,Finset.erase_insert ha,Finset.sum_congr rfl hs,Finset.sum_add_distrib]
  ring

theorem pair_layer (T : Finset ℕ) (F : Finset ℕ → ℝ) :
    (∑ E ∈ T.powerset, if E.card=2 then F E else 0) =
      (∑ p ∈ T, ∑ q ∈ T.erase p, F {p,q})/2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.sum_powerset_insert hp,insert_single_layer T p hp F,ordered_pair_insert T hp F,ih]
    ring

end
end ChenSections.LowerOrdinaryProof
