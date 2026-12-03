import ChenSections.UpperErrorLargeSieve

namespace ChenSections.SectionFour.LargeSieve

open Finset OAI.Ostmann
open scoped BigOperators
noncomputable section

/-- The circle distance between distinct reduced fractions gains their denominators'
common divisor. The right endpoint F of the conductor bin may be nonintegral. -/
theorem shared_divisor_separation {F : ℝ} {q r h k g : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hqF : (q:ℝ) ≤ F) (hrF : (r:ℝ) ≤ F)
    (hh : h < q) (hk : k < r) (hc : h.Coprime q) (kc : k.Coprime r)
    (hne : (q,h) ≠ (r,k)) (hg : 0 < g) (hgq : g ∣ q) (hgr : g ∣ r) (m : ℤ) :
    (g:ℝ)/F^2 ≤ |(h:ℝ)/q - (k:ℝ)/r - m| := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hF := hqR.trans_le hqF
  let t := (h:ℝ)/q - (k:ℝ)/r - m
  have ht : 0 < |t| := by
    have hs := reduced_fraction_circle_separation (q+r) q r h k hq hr
      (by omega) (by omega) hh hk hc kc hne m
    have hsum : (0:ℝ)<((q+r:ℕ):ℝ) := by exact_mod_cast (by omega : 0<q+r)
    exact (one_div_pos.mpr (sq_pos_of_pos hsum)).trans_le hs
  let cross : ℤ := (h:ℤ)*r-(k:ℤ)*q-m*q*r
  have he : (cross:ℝ)=(q:ℝ)*r*t := by
    dsimp [cross,t]
    push_cast
    field_simp
  have hgq' : (g:ℤ) ∣ (q:ℤ) := by exact_mod_cast hgq
  have hgr' : (g:ℤ) ∣ (r:ℤ) := by exact_mod_cast hgr
  have hdiv : (g:ℤ) ∣ cross := dvd_sub (dvd_sub (dvd_mul_of_dvd_right hgr' _) (dvd_mul_of_dvd_right hgq' _))
    (dvd_mul_of_dvd_right hgr' _)
  obtain ⟨v,hv⟩ := hdiv
  have ht' : t≠0 := abs_pos.mp ht
  have hcross : (cross:ℝ)≠0 := by
    rw [he]
    exact mul_ne_zero (mul_ne_zero hqR.ne' hrR.ne') ht'
  have hv0 : v≠0 := by
    intro hv'
    rw [hv,hv',mul_zero,Int.cast_zero] at hcross
    exact hcross rfl
  have hgv : (g:ℝ) ≤ |(cross:ℝ)| := by
    have hg' : (0:ℤ)≤g := by positivity
    have hk' := mul_le_mul_of_nonneg_left (Int.one_le_abs hv0) hg'
    rw [hv,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg g)]
    simpa using (show (g:ℝ)*1 ≤ (g:ℝ)*|(v:ℝ)| by exact_mod_cast hk')
  rw [he,abs_mul,abs_mul,abs_of_pos hqR,abs_of_pos hrR] at hgv
  apply (div_le_iff₀ (sq_pos_of_pos hF)).mpr
  have hprod : (q:ℝ)*r ≤ F^2 := (mul_le_mul hqF hrF hrR.le hF.le).trans_eq (sq F).symm
  exact hgv.trans ((mul_le_mul_of_nonneg_right hprod ht.le).trans_eq (mul_comm _ _))

abbrev BandIndex (S : Finset ℕ) :=
  Σ q : S, {h : ℕ // h ∈ reducedNumerators q.val}

def bandPoint (S : Finset ℕ) (s : BandIndex S) : ℝ := (s.2.val:ℝ)/s.1.val

theorem band_separated (S : Finset ℕ) (F : ℝ) (g : ℕ) (hg : 0 < g)
    (hS : ∀ q ∈ S, 0<q ∧ (q:ℝ)≤F ∧ g∣q) : CircleSeparated (bandPoint S) ((g:ℝ)/F^2) := by
  intro s t hst m
  rcases s with ⟨⟨q,hq⟩,⟨h,hh⟩⟩
  rcases t with ⟨⟨r,hr⟩,⟨k,hk⟩⟩
  have hne : (q,h) ≠ (r,k) := by
    intro he
    have hqr := congrArg Prod.fst he
    have hhk := congrArg Prod.snd he
    dsimp at hqr hhk
    subst r; subst k
    exact hst rfl
  simp only [reducedNumerators,mem_filter,mem_range] at hh hk
  exact shared_divisor_separation (hS q hq).1 (hS r hr).1 (hS q hq).2.1 (hS r hr).2.1
    hh.1 hk.1 hh.2 hk.2 hne hg (hS q hq).2.2 (hS r hr).2.2 m

private theorem band_sum (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ s : BandIndex S,f s.1.val s.2.val)=∑ q ∈ S,∑ h ∈ reducedNumerators q,f q h := by
  rw [Fintype.sum_sigma]
  change (∑ q : S, ∑ h : reducedNumerators q.val, f q.val h.val) = _
  simp_rw [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort S (fun q : ℕ => ∑ h ∈ reducedNumerators q, f q h)

theorem additive_band (S : Finset ℕ) {F : ℝ} {g : ℕ} (hg : 0<g) (hF : 0<F)
    (hS : ∀ q ∈ S, 0<q ∧ (q:ℝ)≤F ∧ g∣q) {M : ℕ} (J : ℤ) (c : Fin M → ℂ) :
    (∑ q ∈ S, ∑ b ∈ reducedNumerators q, ‖additiveSieveSum c J q b‖^2) ≤
      ((M:ℝ)+F^2/g)*∑ n, ‖c n‖^2 := by
  classical
  have h := separated_additive_sieve (bandPoint S) ((g:ℝ)/F^2)
    (div_pos (by exact_mod_cast hg) (sq_pos_of_pos hF)) (band_separated S F g hg hS) M (J:ℝ) c
  have hc : 1/((g:ℝ)/F^2)=F^2/g := by rw [one_div,inv_div]
  rw [hc] at h
  change (∑ s : BandIndex S, ‖∑ n, c n*sieveHalfPhase
    (2*((J:ℝ)+(n.val:ℝ))*((s.2.val:ℝ)/s.1.val))‖^2) ≤ _ at h
  rw [band_sum S (fun q b => ‖∑ n,c n*sieveHalfPhase
    (2*((J:ℝ)+(n.val:ℝ))*((b:ℝ)/q))‖^2)] at h
  simpa only [additiveSieveSum,sieveAdditivePhase_eq_half] using h

def oddColumn {M q : ℕ} (J : ℤ) (a : Fin M → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ j, a j * χ ((2*(J+(j.val:ℤ))+1:ℤ):ZMod q)

private def numeratorEquiv (q : ℕ) [NeZero q] :
    (ZMod q)ˣ ≃ {h : ℕ // h∈reducedNumerators q} where
  toFun u := ⟨(u:ZMod q).val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun h := ZMod.unitOfCoprime h.val (mem_filter.mp h.property).2
  left_inv _u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv h := Subtype.ext (ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp h.property).1))

private theorem additive_phase (q h : ℕ) [NeZero q] (n : ℤ) :
    sieveAdditivePhase q h n=ZMod.stdAddChar ((h:ZMod q)*(n:ZMod q)) := by
  have he : (h:ZMod q)*(n:ZMod q)=(((h:ℤ)*n:ℤ):ZMod q) := by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold sieveAdditivePhase
  congr 1
  push_cast
  ring

private theorem odd_energy (q : ℕ) [NeZero q] (hq : Nat.Coprime 2 q)
    (family : Finset (DirichletCharacter ℂ q)) (hf : ∀ χ ∈ family, χ.IsPrimitive)
    {M : ℕ} (J : ℤ) (c : Fin M → ℂ) :
    (q:ℝ)/q.totient*(∑ χ ∈ family, ‖oddColumn J c χ‖^2) ≤
      ∑ h ∈ reducedNumerators q, ‖additiveSieveSum (fun n => star (c n)) J q h‖^2 := by
  classical
  let two := ZMod.unitOfCoprime 2 hq
  let n (j : Fin M) : ZMod q := ((J+(j.val:ℤ):ℤ):ZMod q)
  let f (u : (ZMod q)ˣ) := ‖∑ j, star (c j)*ZMod.stdAddChar ((u:ZMod q)*n j)‖^2
  have h := primitive_inverse_energy family hf (fun j => star (c j))
    (fun j => ((2*(J+(j.val:ℤ))+1:ℤ):ZMod q))
  have hχ (χ : DirichletCharacter ℂ q) : ‖∑ j, star (c j)*χ⁻¹ ((2*(J+(j.val:ℤ))+1:ℤ):ZMod q)‖ =
      ‖oddColumn J c χ‖ := by
    rw [←norm_star (oddColumn J c χ)]
    congr 1
    simp only [oddColumn,star_sum,star_mul,MulChar.star_apply',mul_comm]
  have hu (u : (ZMod q)ˣ) :
      ‖∑ j, star (c j)*ZMod.stdAddChar ((u:ZMod q)*((2*(J+(j.val:ℤ))+1:ℤ):ZMod q))‖^2 = f (u*two) := by
    have hterm (j : Fin M) :
        star (c j)*ZMod.stdAddChar ((u:ZMod q)*((2*(J+(j.val:ℤ))+1:ℤ):ZMod q)) =
        ZMod.stdAddChar (u:ZMod q)*(star (c j)*ZMod.stdAddChar (((u*two:(ZMod q)ˣ):ZMod q)*n j)) := by
      have he : ((u:ZMod q)*((2*(J+(j.val:ℤ))+1:ℤ):ZMod q)) =
          (u:ZMod q)+(((u*two:(ZMod q)ˣ):ZMod q)*n j) := by
        change (u:ZMod q)*_=(u:ZMod q)+((u:ZMod q)*((2:ℕ):ZMod q))*n j
        dsimp [n]
        push_cast
        ring
      rw [he,AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm]
    rw [←mul_sum,norm_mul]
    simp [f,ZMod.stdAddChar_apply]
  simp_rw [hχ,hu] at h
  rw [show (∑ u, f (u*two)) = ∑ u, f u from (Equiv.mulRight two).bijective.sum_comp f] at h
  have ht : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have heq (v : ℕ → ℝ) : (∑ b ∈ reducedNumerators q,v b) =
      ∑ u : (ZMod q)ˣ,v (u:ZMod q).val := by
    rw [← Finset.sum_coe_sort]
    exact ((numeratorEquiv q).sum_comp (fun b => v b.val)).symm
  rw [heq,div_mul_eq_mul_div,div_le_iff₀ ht]
  simpa only [f,n,additiveSieveSum,additive_phase,ZMod.natCast_zmod_val,mul_comm] using h

/-- The primitive-character form of (29), with a different weight at each conductor. -/
theorem odd_band_mean_square (S : Finset ℕ) {F B : ℝ} {g : ℕ} (hg : 0<g) (hF : 0<F)
    (hB : 0≤B) (hS : ∀ q ∈ S, 0<q ∧ (q:ℝ)≤F ∧ g∣q ∧ Nat.Coprime 2 q)
    (w : ℕ → ℝ) (hw : ∀ q ∈ S, w q≤B*q)
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (hf : ∀ q ∈ S, ∀ χ ∈ family q, χ.IsPrimitive)
    {M : ℕ} (J : ℤ) (c : Fin M → ℂ) :
    (∑ q ∈ S, w q/q.totient*(∑ χ ∈ family q, ‖oddColumn J c χ‖^2)) ≤
      B*((M:ℝ)+F^2/g)*(∑ j, ‖c j‖^2) := by
  calc
    _ ≤ ∑ q ∈ S, B*(∑ h ∈ reducedNumerators q, ‖additiveSieveSum (fun j => star (c j)) J q h‖^2) := by
      apply sum_le_sum
      intro q hq
      let : NeZero q := ⟨(hS q hq).1.ne'⟩
      calc
        _ ≤ (B*q)/q.totient*(∑ χ ∈ family q, ‖oddColumn J c χ‖^2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hw q hq) (by positivity)) (by positivity)
        _ = B*((q:ℝ)/q.totient*(∑ χ ∈ family q, ‖oddColumn J c χ‖^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (odd_energy q (hS q hq).2.2.2 (family q) (hf q hq) J c) hB
    _ ≤ _ := by
      rw [←mul_sum,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [norm_star] using additive_band S hg hF
        (fun q hq => ⟨(hS q hq).1,(hS q hq).2.1,(hS q hq).2.2.1⟩) J (fun j => star (c j))

end
end ChenSections.SectionFour.LargeSieve
