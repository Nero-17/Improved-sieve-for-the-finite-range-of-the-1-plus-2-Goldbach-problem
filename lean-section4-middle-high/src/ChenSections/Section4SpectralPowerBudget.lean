import ChenSections.Section4SpectralPowerTail
import ChenSections.Section4WindowHarmonic
import ChenSections.IntegratedZetaPerronFormula

namespace ChenSections.Section4Spectrum.Window
open Real Finset
noncomputable section

theorem image_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ)
    (f : ℕ → ℝ) (hf : ∀ n, 0≤f n) : ∑ n∈s.image g,f n ≤ ∑ i∈s,f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases hh : g a ∈ s.image g
    · rw [insert_eq_of_mem hh]; linarith [hf (g a)]
    · rw [sum_insert hh]; linarith

private theorem square_charge (W : Window) [GeneralizedRiemannHypothesis]
    (hL : 100≤W.left) (hR : W.right≤2*W.left) (s : Finset ℕ)
    (hs : ∀p∈s,p.Prime ∧ W.left/2≤Real.log p ∧ Real.log p≤W.right/2) :
    (∑ p∈s,W.powerCharge (p^2)) ≤ 1 := by
  have hab : W.left/2≤W.right/2 := by linarith [W.lower,W.plateau,W.upper]
  have ha : 0<W.left/2 := by linarith
  have hc : 23≤exp (W.left/2) := by linarith [add_one_le_exp (W.left/2)]
  have h := Section4Windows.closed_harmonic IntegratedZetaPerron.integrated_psi_bound ha hc hab s hs
  have hlog : log (W.right/2/(W.left/2)) ≤ 1 := by
    have hr : 0<W.right/2 := ha.trans_le hab
    exact (log_le_sub_one_of_pos (div_pos hr ha)).trans (by
      have : W.right/2/(W.left/2) ≤ 2 := (div_le_iff₀ ha).mpr (by linarith)
      linarith)
  have hsmall (x c : ℝ) (hx : 50≤x) (hc' : 0≤c) (hc : c≤1) :
      Section4Windows.endpointError c x ≤ 1/2 := by
    unfold Section4Windows.endpointError
    apply (div_le_iff₀ (by linarith)).mpr
    have e₁ : exp (-x/4) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e₂ : exp (-x/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith only [mul_le_of_le_one_right hc' e₁,e₂,hc,hx]
  have hs₁ := hsmall (W.left/2) 0.44 (by linarith) (by norm_num) (by norm_num)
  have hs₂ := hsmall (W.right/2) 0.48 (by linarith) (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ p∈s, (1/2:ℝ)*(1/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      simpa [Nat.cast_pow,sqrt_sq (show 0≤(p:ℝ) by positivity),div_eq_mul_inv] using
        W.powerCharge_le (hs p hp).1 (by decide : 0<2)
    _ ≤ _ := by rw [←mul_sum]; linarith

theorem power_budget (W : Window) [GeneralizedRiemannHypothesis] (N : ℕ)
    (hL : 100≤W.left) (hR : W.right≤2*W.left) :
    (∑ n∈range N,W.powerCharge n) ≤ 1+8/3 := by
  classical
  let S : Finset ℕ := (range N).filter (fun p : ℕ => p.Prime ∧ W.left/2≤log p ∧ log p≤W.right/2)
  let T := (range N) ×ˢ (range N)
  let g : ℕ ⊕ (ℕ × ℕ) → ℕ := Sum.elim (fun p => p^2) (fun ij => (ij.1+2)^(ij.2+3))
  have hsquare := W.square_charge hL hR S (fun p hp => (mem_filter.mp hp).2)
  have him : ((range N).filter (fun n => W.powerCharge n≠0)) ⊆ (S.disjSum T).image g := by
    intro n hn
    obtain ⟨hnN,hc⟩ := mem_filter.mp hn
    have hnN := mem_range.mp hnN
    obtain ⟨p,k,hp,hk,rfl,hl,hr⟩ := W.powerCharge_support hc
    have hpN : p<N := lt_of_le_of_lt (Nat.le_of_dvd (pow_pos hp.pos k)
      (dvd_pow_self p (by omega : k≠0))) hnN
    by_cases hk' : k=2
    · subst k
      norm_num [Nat.cast_pow,Real.log_pow] at hl hr
      exact mem_image.mpr ⟨Sum.inl p,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr hpN,
        hp,by linarith,by linarith⟩),rfl⟩
    · have hkN : k<N := (show k<2^k from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le k) |>.trans hnN
      refine mem_image.mpr ⟨Sum.inr (p-2,k-3),inr_mem_disjSum.mpr
        (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩),?_⟩
      change (p-2+2)^(k-3+3)=p^k
      rw [Nat.sub_add_cancel hp.two_le,Nat.sub_add_cancel (by omega : 3≤k)]
  calc
    _ = ∑ n∈(range N).filter (fun n => W.powerCharge n≠0),W.powerCharge n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : W.powerCharge n=0 <;> simp [hn]
    _ ≤ ∑ n∈(S.disjSum T).image g,W.powerCharge n :=
      sum_le_sum_of_subset_of_nonneg him (fun n _ _ => W.powerCharge_nonneg n)
    _ ≤ ∑ i∈S.disjSum T,W.powerCharge (g i) :=
      image_bound _ _ _ W.powerCharge_nonneg
    _ = (∑ p∈S,W.powerCharge (p^2))+
        ∑ i∈range N,∑ j∈range N,W.powerCharge ((i+2)^(j+3)) := by
      simp [sum_disjSum,T,g,sum_product]
    _ ≤ _ := add_le_add hsquare (W.high_power_sum N)

end
end ChenSections.Section4Spectrum.Window
