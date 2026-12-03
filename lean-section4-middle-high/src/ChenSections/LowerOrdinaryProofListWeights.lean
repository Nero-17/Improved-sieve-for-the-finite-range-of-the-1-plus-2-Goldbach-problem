import ChenSections.LowerOrdinaryProofAmplitude
import ChenSections.LowerOrdinaryProofRowMass

/-! The sparse conductor sum in exactly the list coordinates of the
printed row coefficients. -/

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof
open scoped BigOperators Classical
noncomputable section

theorem ordered_pair_list (L : List ℕ) (hn : L.Nodup) (F : Finset ℕ → ℝ) :
    (∑ p ∈ L.toFinset, ∑ q ∈ L.toFinset.erase p, F {p,q})/2 =
      pairSum (fun p q => F {p,q}) L := by
  induction L with
  | nil => simp [pairSum]
  | cons p L ih =>
    have h := List.nodup_cons.mp hn
    have hp : p ∉ L.toFinset := by simpa using h.1
    simp only [List.toFinset_cons,pairSum]
    rw [ordered_pair_insert L.toFinset hp F,sum_of_nodup_list L h.2 (fun q => F {p,q})]
    linarith [ih h.2]

theorem pair_sum_congr_in {R : Type*} [AddCommMonoid R] (L : List ℕ) (hn : L.Nodup) (f g : ℕ → ℕ → R)
    (hc : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → f p q = g p q) : pairSum f L = pairSum g L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h := List.nodup_cons.mp hn
    simp only [pairSum]
    rw [show L.map (f p) = L.map (g p) by
      apply List.map_congr_left
      intro q hq
      exact hc p (by simp) q (List.mem_cons_of_mem _ hq) (fun h' => h.1 (h' ▸ hq))]
    rw [ih h.2 (fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]

theorem real_density_cast (p : ℕ) : ((density p : ℚ) : ℝ) = realDensity p := by
  unfold density realDensity
  push_cast
  rfl

private theorem pair_density_nonneg (L : List ℕ) (hp : ∀ p ∈ L, 2 < p) :
    0 ≤ pairSum (fun p q => density p * density q) L := by
  have hpos (p : ℕ) (h : 2 < p) : 0 ≤ density p := by
    have h' : (2 : ℚ) < p := by exact_mod_cast h
    unfold density
    exact div_nonneg zero_le_one (by linarith)
  induction L with
  | nil => simp [pairSum]
  | cons p L ih =>
    apply add_nonneg _ (ih (fun q h => hp q (List.mem_cons_of_mem _ h)))
    apply List.sum_nonneg
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (hpos p (hp _ (by simp))) (hpos q (hp _ (List.mem_cons_of_mem _ hq)))

theorem conductor_sum_on_list (L : List ℕ) (hn : L.Nodup) (hp : ∀ p ∈ L, 2 < p)
    (hden : blockDensity L < 1) (cost : Finset ℕ → ℝ) :
    conductorAmplitude L.toFinset realDensity (fun E => secondOrderCoefficient L.toFinset E realDensity) cost =
      (trivialMass L : ℝ)*cost ∅ +
        (L.map (fun p => (singletonMass L p : ℝ)*cost {p})).sum +
        pairSum (fun p q => (pairedMass p q : ℝ)*cost {p,q}) L := by
  let F (E : Finset ℕ) := |secondOrderCoefficient L.toFinset E realDensity| *
    (∏ p ∈ E, (1-realDensity p))*cost E
  have hf (E : Finset ℕ) (_ : E ⊆ L.toFinset) (hc : 2 < E.card) : F E=0 := by
    have he : E≠∅ := by rintro rfl; simp at hc
    simp [F,secondOrderCoefficient,he,show E.card≠1 by omega,show E.card≠2 by omega]
  have hd : (∑ p ∈ L.toFinset, realDensity p) = (blockDensity L : ℝ) := by
    have h := congrArg (fun v : ℚ => (v : ℝ)) (sum_of_nodup_list L hn density)
    push_cast at h
    unfold blockDensity
    push_cast
    simpa only [real_density_cast] using h
  change (∑ E ∈ L.toFinset.powerset, F E) = _
  rw [sparse_conductor_sum L.toFinset F hf, ordered_pair_list L hn F, sum_of_nodup_list L hn]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · have hx : secondOrderCoefficient L.toFinset ∅ realDensity = (trivialMass L : ℝ) := by
      apply Complex.ofReal_injective
      rw [quadratic_upper_to_real,trivial_row_mass L hn]
      norm_cast
    have hy : 0 ≤ trivialMass L := by
      unfold trivialMass
      linarith [pair_density_nonneg L hp]
    simp [F,hx,abs_of_nonneg (by exact_mod_cast hy : (0:ℝ) ≤ (trivialMass L : ℝ))]
  · congr 1
    apply List.map_congr_left
    intro p hpL
    have ht : p ∈ L.toFinset := by simpa using hpL
    have hd' := Finset.sum_erase_add L.toFinset realDensity ht
    have hg : 0 ≤ realDensity p := by
      have hpr : (2 : ℝ) < p := by exact_mod_cast hp p hpL
      unfold realDensity
      exact div_nonneg zero_le_one (by linarith)
    have hSUM : (∑ x ∈ L.toFinset.erase p, realDensity x) - 1 ≤ 0 := by
      rw [hd] at hd'
      linarith [show (blockDensity L : ℝ) < 1 by exact_mod_cast hden]
    simp only [F,secondOrderCoefficient,Finset.singleton_ne_empty,ite_false,Finset.card_singleton,
      ite_true,Finset.sdiff_singleton_eq_erase,abs_of_nonpos hSUM,Finset.prod_singleton]
    unfold singletonMass
    push_cast
    rw [real_density_cast,← hd,← hd']
    ring
  · apply pair_sum_congr_in L hn
    intro p hpL q hqL hne
    have hc : ({p,q} : Finset ℕ).card=2 := by simp [Finset.card_insert_of_notMem,hne]
    simp only [F,secondOrderCoefficient,Finset.insert_ne_empty,ite_false,hc,OfNat.ofNat_ne_one,
      ite_true,abs_one,one_mul,Finset.prod_insert (by simpa using hne : p ∉ ({q} : Finset ℕ)),Finset.prod_singleton]
    unfold pairedMass
    push_cast
    simp only [real_density_cast]

end
end ChenSections.LowerOrdinaryProof
