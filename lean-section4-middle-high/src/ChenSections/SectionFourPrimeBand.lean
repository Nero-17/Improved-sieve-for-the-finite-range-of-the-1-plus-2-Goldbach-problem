import ChenSections.SectionFourLargeSieve

namespace ChenSections.SectionFour.LargeSieve

open Finset
open scoped BigOperators
noncomputable section

private theorem reindex_odd {T : Type*} [AddCommMonoid T] (P : Finset ℕ) (J M : ℕ)
    (hP : ∀ p ∈ P, Odd p ∧ J ≤ p/2 ∧ p/2 < J+M) (v : ℕ → T) :
    (∑ i : Fin M, if 2*(J+i.val)+1∈P then v (2*(J+i.val)+1) else 0) = ∑ p ∈ P, v p := by
  classical
  let pick (i : Fin M) := 2*(J+i.val)+1
  let selected := (univ : Finset (Fin M)).filter (fun i => pick i∈P)
  have hset : selected.image pick=P := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨⟨w,hw⟩,hl,hu⟩ := hP p hp
      let i : Fin M := ⟨p/2-J,by omega⟩
      have he : pick i=p := by dsimp [pick,i]; omega
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [he] using hp⟩,he⟩
  change (∑ i : Fin M, if pick i∈P then v (pick i) else 0)=_
  calc
    _ = ∑ i ∈ selected,v (pick i) := by simp only [selected,sum_filter]
    _ = ∑ p ∈ selected.image pick,v p := by
      rw [sum_image]
      intro a _ b _ he
      apply Fin.ext
      dsimp [pick] at he
      omega
    _ = _ := by rw [hset]

/-- Formula (29) for an actual set of odd primes. The character columns retain
arbitrary complex phases and any ramp whose squared coefficient is at most 1/p. -/
theorem prime_band_mean_square (S P : Finset ℕ) {A U F B H : ℝ} {g : ℕ}
    (hg : 0<g) (hF : 0<F) (hB : 0≤B) (hAU : A≤U)
    (hS : ∀ q ∈ S, 0<q ∧ (q:ℝ)≤F ∧ g∣q ∧ Nat.Coprime 2 q)
    (w : ℕ → ℝ) (hw : ∀ q ∈ S, w q≤B*q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (hf : ∀ q ∈ S, ∀ χ ∈ family q, χ.IsPrimitive)
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ A≤(p:ℝ) ∧ (p:ℝ)≤U)
    (c : ℕ → ℂ) (hc : ∀ p ∈ P, ‖c p‖^2 ≤ 1/(p:ℝ))
    (hH : (∑ p ∈ P, 1/(p:ℝ)) ≤ H) :
    (∑ q ∈ S, w q/q.totient*∑ χ ∈ family q, ‖∑ p ∈ P,c p*χ (p:ZMod q)‖^2) ≤
      B*((U-A)/2+1+F^2/g)*H := by
  classical
  have hH0 : 0≤H := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hH
  rcases P.eq_empty_or_nonempty with h | h
  · subst P
    have hspan : 0≤U-A := sub_nonneg.mpr hAU
    simpa using (show 0≤B*((U-A)/2+1+F^2/g)*H by positivity)
  let J := P.min' h/2
  let M := P.max' h/2+1-J
  have hmin := P.min'_mem h
  have hmax := P.max'_mem h
  have hMM : J+M=P.max' h/2+1 := by
    have hle := P.min'_le _ hmax
    dsimp [J,M]; omega
  have hind (p : ℕ) (hp : p∈P) : Odd p ∧ J≤p/2 ∧ p/2<J+M := by
    refine ⟨(hP p hp).1.odd_of_ne_two (hP p hp).2.1,?_,?_⟩
    · exact Nat.div_le_div_right (P.min'_le _ hp)
    · rw [hMM]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (P.le_max' _ hp))
  have hlength : (M:ℝ)≤(U-A)/2+1 := by
    have hod (p : ℕ) (hp : p∈P) : 2*(p/2)+1=p := by obtain ⟨t,ht⟩ := (hind p hp).1; omega
    have he : 2*M+P.min' h=P.max' h+2 := by
      have h1 := hod _ hmin
      have h2 := hod _ hmax
      dsimp [J] at hMM
      omega
    have he' : 2*(M:ℝ)+P.min' h=(P.max' h:ℝ)+2 := by exact_mod_cast he
    linarith [(hP _ hmin).2.2.1,(hP _ hmax).2.2.2]
  let coeff (i : Fin M) := if 2*(J+i.val)+1∈P then c (2*(J+i.val)+1) else 0
  have hchar (q : ℕ) (χ : DirichletCharacter ℂ q) : oddColumn (J:ℤ) coeff χ =
      ∑ p ∈ P,c p*χ (p:ZMod q) := by
    rw [←reindex_odd P J M hind (fun p => c p*χ (p:ZMod q))]
    unfold oddColumn
    apply sum_congr rfl
    intro i _
    simp only [coeff,ite_mul,zero_mul]
    push_cast <;> rfl
  have he : (∑ i, ‖coeff i‖^2) ≤ H := by
    calc
      _ = ∑ p ∈ P, ‖c p‖^2 := by
        rw [←reindex_odd P J M hind (fun p => ‖c p‖^2)]
        apply sum_congr rfl
        intro i _
        by_cases h' : 2*(J+i.val)+1∈P <;> simp [coeff,h']
      _ ≤ _ := (sum_le_sum hc).trans hH
  have hlarge := odd_band_mean_square S hg hF hB hS w hw family hf (J:ℤ) coeff
  simp_rw [hchar] at hlarge
  apply hlarge.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlength]) hB) he
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hB (by
      have : 0≤U-A := sub_nonneg.mpr hAU
      positivity))

end
end ChenSections.SectionFour.LargeSieve
