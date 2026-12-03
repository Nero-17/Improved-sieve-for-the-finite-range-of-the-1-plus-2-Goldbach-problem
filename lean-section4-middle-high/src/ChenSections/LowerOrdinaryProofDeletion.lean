import ChenSections.LowerOrdinaryProofCharacters

/-! Effect of deleting a small prime divisor of N from the upper
sieve, for both the constant coefficient and the character remainder. -/

namespace ChenSections.LowerOrdinaryProof

open scoped BigOperators Classical
noncomputable section

def conductorAmplitude (T : Finset ℕ) (g : ℕ → ℝ) (coefficient cost : Finset ℕ → ℝ) : ℝ :=
  ∑ E ∈ T.powerset, |coefficient E| * (∏ p ∈ E, (1-g p)) * cost E

/-- Removing p evaluates its congruence indicator at zero, replacing each
centered coefficient by c(E)-g(p)c(E∪{p}). This contraction holds for
every nonnegative conductor cost increasing under adjoining p. -/
theorem conductor_amplitude_deletion (T : Finset ℕ) {p : ℕ} (hp : p ∉ T)
    (g : ℕ → ℝ) (hg : ∀ q ∈ insert p T, 0 ≤ g q ∧ g q ≤ 1)
    (c cost : Finset ℕ → ℝ)
    (hcost : ∀ E ⊆ T, 0 ≤ cost E ∧ cost E ≤ cost (insert p E)) :
    (1-g p) * conductorAmplitude T g (fun E => c E - g p*c (insert p E)) cost ≤
      conductorAmplitude (insert p T) g c cost := by
  have hgp := hg p (Finset.mem_insert_self ..)
  unfold conductorAmplitude
  rw [Finset.mul_sum, Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro E hE
  have hs := Finset.mem_powerset.mp hE
  have hc := hcost E hs
  have hn : p ∉ E := fun h => hp (hs h)
  rw [Finset.prod_insert hn]
  let mass := ∏ q ∈ E, (1-g q)
  have hm : 0 ≤ mass := Finset.prod_nonneg (fun q h => sub_nonneg.mpr (hg q (Finset.mem_insert_of_mem (hs h))).2)
  have hbound : |c E - g p*c (insert p E)| ≤ |c E| + g p*|c (insert p E)| := by
    simpa only [abs_mul,abs_of_nonneg hgp.1] using abs_sub (c E) (g p*c (insert p E))
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hgp.2))
    (mul_nonneg hm hc.1)
  have hleft := mul_le_of_le_one_left (mul_nonneg (mul_nonneg (abs_nonneg (c E)) hm) hc.1)
    (show 1-g p ≤ 1 by linarith [hgp.1])
  have hright := mul_le_of_le_one_left (mul_nonneg (mul_nonneg
    (mul_nonneg (abs_nonneg (c (insert p E))) (sub_nonneg.mpr hgp.2)) hm) hc.1) hgp.2
  have hmo := mul_le_mul_of_nonneg_left hc.2 (mul_nonneg (mul_nonneg (abs_nonneg (c (insert p E)))
    (sub_nonneg.mpr hgp.2)) hm)
  change (1-g p) * (|c E - g p*c (insert p E)| * mass * cost E) ≤
    |c E| * mass * cost E + |c (insert p E)| * ((1-g p)*mass) * cost (insert p E)
  linarith only [ht,hleft,hright,hmo]

def secondOrderCoefficient (T E : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  if E = ∅ then
    1 - ∑ p ∈ T, g p + ((∑ p ∈ T, g p)^2-∑ p ∈ T, (g p)^2)/2
  else if E.card = 1 then (∑ p ∈ T \ E, g p)-1
  else if E.card = 2 then 1 else 0

/-- The deletion rule is the actual algebraic rule for the quadratic
Bonferroni coefficient, simultaneously at all possible tail conductors. -/
theorem quadratic_coefficient_deletion (T E : Finset ℕ) {p : ℕ} (hp : p ∉ T)
    (hs : E ⊆ T) (g : ℕ → ℝ) :
    secondOrderCoefficient T E g =
      secondOrderCoefficient (insert p T) E g - g p*secondOrderCoefficient (insert p T) (insert p E) g := by
  have hn : p ∉ E := fun h => hp (hs h)
  have hd : insert p T \ insert p E = T \ E := by
    ext q
    by_cases h : q=p
    · subst q
      simp [hp]
    · simp [h]
  have h' : insert p T \ E = insert p (T \ E) := by
    ext q
    by_cases h : q=p
    · subst q
      simp [hn]
    · simp [h]
  have hn' : p ∉ T \ E := fun h => hp (Finset.mem_sdiff.mp h).1
  by_cases hempty : E=∅
  · subst E
    simp [secondOrderCoefficient,hp,Finset.sum_insert]
    ring
  · have hcard : E.card ≠ 0 := fun h => hempty (Finset.card_eq_zero.mp h)
    simp only [secondOrderCoefficient,hempty,ite_false,Finset.insert_ne_empty,
      Finset.card_insert_of_notMem hn,hd,h',Finset.sum_insert hn']
    split_ifs <;> first | (exfalso; omega) | ring

theorem quadratic_amplitude_deletion (T : Finset ℕ) {p : ℕ} (hp : p ∉ T)
    (g : ℕ → ℝ) (hg : ∀ q ∈ insert p T, 0 ≤ g q ∧ g q ≤ 1)
    (cost : Finset ℕ → ℝ) (hc : ∀ E ⊆ T, 0 ≤ cost E ∧ cost E ≤ cost (insert p E)) :
    (1-g p) * conductorAmplitude T g (fun E => secondOrderCoefficient T E g) cost ≤
      conductorAmplitude (insert p T) g (fun E => secondOrderCoefficient (insert p T) E g) cost := by
  have he : conductorAmplitude T g (fun E => secondOrderCoefficient T E g) cost =
      conductorAmplitude T g (fun E => secondOrderCoefficient (insert p T) E g -
        g p*secondOrderCoefficient (insert p T) (insert p E) g) cost := by
    unfold conductorAmplitude
    apply Finset.sum_congr rfl
    intro E hE
    dsimp only
    rw [quadratic_coefficient_deletion T E hp (Finset.mem_powerset.mp hE) g]
  rw [he]
  exact conductor_amplitude_deletion T hp g hg (fun E => secondOrderCoefficient (insert p T) E g) cost hc

theorem principal_coefficient_deletion (T : Finset ℕ) {p : ℕ} (hp : p ∉ T)
    (g : ℕ → ℝ) (hg : ∀ q ∈ insert p T, 0 ≤ g q) :
    (1-g p)*secondOrderCoefficient T ∅ g ≤ secondOrderCoefficient (insert p T) ∅ g := by
  have hsum (q : ℕ) (hq : q ∈ T) : g q ≤ ∑ r ∈ T, g r :=
    Finset.single_le_sum (fun r h => hg r (Finset.mem_insert_of_mem h)) hq
  have hsq : (∑ q ∈ T, (g q)^2) ≤ (∑ q ∈ T, g q)^2 := by
    rw [pow_two,Finset.sum_mul]
    exact Finset.sum_le_sum (fun q h => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hsum q h) (hg q (Finset.mem_insert_of_mem h)))
  have h := mul_nonneg (hg p (Finset.mem_insert_self ..)) (sub_nonneg.mpr hsq)
  simp only [secondOrderCoefficient,ite_true,Finset.sum_insert hp]
  linarith only [h]

/-- Iterate a one-prime contraction over precisely the deleted indices,
retaining the full product gained by changing the normalization V_N. -/
theorem iterate_deletions (T R : Finset ℕ) (hd : Disjoint R T)
    (g : ℕ → ℝ) (hg : ∀ q ∈ R, g q ≤ 1) (F : Finset ℕ → ℝ)
    (hstep : ∀ q ∈ R, ∀ X ⊆ R ∪ T, q ∉ X → (1-g q)*F X ≤ F (insert q X)) :
    (∏ p ∈ R, (1-g p))*F T ≤ F (R ∪ T) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have hR : R ⊆ insert p R := Finset.subset_insert .. 
    have hsub : R ∪ T ⊆ insert p R ∪ T := Finset.union_subset_union_left hR
    have hpT := Finset.disjoint_left.mp hd (Finset.mem_insert_self p R)
    have hsurv := sub_nonneg.mpr (hg p (Finset.mem_insert_self ..))
    have hprev := ih (hd.mono_left hR) (fun q h => hg q (hR h)) (fun q h X hx => hstep q (hR h) X (hx.trans hsub))
    have hnext := hstep p (Finset.mem_insert_self ..) (R ∪ T) hsub
      (show p ∉ R ∪ T by simp [hp,hpT])
    rw [Finset.prod_insert hp, Finset.insert_union,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprev hsurv).trans hnext

end
end ChenSections.LowerOrdinaryProof
