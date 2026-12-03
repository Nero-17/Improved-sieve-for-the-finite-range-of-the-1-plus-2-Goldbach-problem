import ChenSections.Section4SpectralPowerBudget
import ChenSections.Section4SpectralPowerIntegral

namespace ChenSections.Section4Spectrum.Window
open Real Finset
noncomputable section

def primePowerFee (W : Window) : ℝ :=
  (log (W.right/W.left)+Section4Windows.endpointError 0.44 (W.left/2)+
      Section4Windows.endpointError 0.48 (W.right/2))/2 +
    (∑ j∈range 22,exponentFee W.left (j+3)) +
    (1+2/(25/2-1))*exp (-(25/2)*log 2)/(25*(1-exp (-log 2/2)))

theorem prime_power_fee [GeneralizedRiemannHypothesis] (W : Window) (N : ℕ) (hl : 8≤W.left) :
    (∑ n∈range N,W.powerCharge n) ≤ W.primePowerFee := by
  classical
  let S : Finset ℕ := (range N).filter (fun p : ℕ => p.Prime ∧ W.left/2≤log p ∧ log p≤W.right/2)
  let P : Finset ℕ := (range N).filter Nat.Prime
  let T := (range N) ×ˢ P
  let g : ℕ ⊕ (ℕ × ℕ) → ℕ := Sum.elim (fun p => p^2) (fun jp => jp.2^(jp.1+3))
  have hright := W.lower.le.trans (W.plateau.trans W.upper.le)
  have hexp : (23:ℝ)≤exp (W.left/2) := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤4) 4
    norm_num [sum_range_succ,Nat.factorial] at h
    exact (by linarith : (23:ℝ)≤exp 4).trans (exp_le_exp.mpr (by linarith))
  have hh := Section4Windows.closed_harmonic IntegratedZetaPerron.integrated_psi_bound
    (by linarith : 0<W.left/2) hexp (by linarith : W.left/2≤W.right/2) S
    (fun p hp => (mem_filter.mp hp).2)
  rw [show W.right/2/(W.left/2)=W.right/W.left by ring] at hh
  have hsquare : (∑ p∈S,W.powerCharge (p^2)) ≤
      (log (W.right/W.left)+Section4Windows.endpointError 0.44 (W.left/2)+
        Section4Windows.endpointError 0.48 (W.right/2))/2 := by
    have h := sum_le_sum (fun p (hp : p∈S) => show W.powerCharge (p^2)≤(1/2:ℝ)*(1/(p:ℝ)) from
      by simpa [Nat.cast_pow,sqrt_sq (show 0≤(p:ℝ) by positivity),div_eq_mul_inv] using
        W.powerCharge_le (mem_filter.mp hp).2.1 (by decide : 0<2))
    rw [←mul_sum] at h
    linarith
  have him : ((range N).filter (fun n => W.powerCharge n≠0)) ⊆ (S.disjSum T).image g := by
    intro n hn
    obtain ⟨hnN,hc⟩ := mem_filter.mp hn
    have hnN := mem_range.mp hnN
    obtain ⟨p,k,hp,hk,rfl,hL,hR⟩ := W.powerCharge_support hc
    have hpN : p<N := lt_of_le_of_lt (Nat.le_of_dvd (pow_pos hp.pos k)
      (dvd_pow_self p (by omega : k≠0))) hnN
    by_cases hk' : k=2
    · subst k
      norm_num [Nat.cast_pow,Real.log_pow] at hL hR
      exact mem_image.mpr ⟨Sum.inl p,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr hpN,
        hp,by linarith,by linarith⟩),rfl⟩
    · have hkN := (show k<2^k from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le k)
          |>.trans hnN
      refine mem_image.mpr ⟨Sum.inr (k-3,p),inr_mem_disjSum.mpr
        (mem_product.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_range.mpr hpN,hp⟩⟩),?_⟩
      change p^(k-3+3)=p^k
      rw [Nat.sub_add_cancel (by omega : 3≤k)]
  have htail : (∑ j∈range N,exponentFee W.left (j+3)) ≤
      (∑ j∈range 22,exponentFee W.left (j+3)) +
      (1+2/(25/2-1))*exp (-(25/2)*log 2)/(25*(1-exp (-log 2/2))) := by
    have h := sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N≤22+N))
      (fun j _ _ => exponentFee_nonneg W.left (show 3≤j+3 by omega))
    rw [sum_range_add] at h
    simp_rw [show ∀ j : ℕ,22+j+3=j+25 by omega] at h
    exact h.trans (add_le_add le_rfl (exponentFee_tail_sum W.left N))
  calc
    _ = ∑ n∈(range N).filter (fun n => W.powerCharge n≠0),W.powerCharge n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : W.powerCharge n=0 <;> simp [hn]
    _ ≤ ∑ n∈(S.disjSum T).image g,W.powerCharge n :=
      sum_le_sum_of_subset_of_nonneg him (fun n _ _ => W.powerCharge_nonneg n)
    _ ≤ ∑ i∈S.disjSum T,W.powerCharge (g i) := image_bound _ _ _ W.powerCharge_nonneg
    _ = (∑ p∈S,W.powerCharge (p^2)) + ∑ j∈range N,∑ p∈P,W.powerCharge (p^(j+3)) := by
      simp [sum_disjSum,T,g,sum_product]
    _ ≤ _ := (add_le_add hsquare ((sum_le_sum (fun j _ => prime_power_exponent_sum W
      (show 3≤j+3 by omega) P (fun p hp => (mem_filter.mp hp).2))).trans htail)).trans_eq (by
        unfold primePowerFee
        ring)

end
end ChenSections.Section4Spectrum.Window
