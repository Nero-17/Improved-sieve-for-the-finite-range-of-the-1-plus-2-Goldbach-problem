import ChenSections.LowerSwitchedProofCharacters

/-! Extraction of the principal character from every actual switched modulus. -/

namespace ChenSections.LowerSwitchedProofProjection

open LowerSwitchedProof LowerSwitchedProofCharacters Complex
open scoped BigOperators Classical
noncomputable section

def sievePrimes (N : ℕ) := retained headPrimes N ∪ retained tailPrimes N

theorem signedSieve_congr {N : ℕ} {f g : Finset ℕ → ℂ}
    (hfg : ∀ s ⊆ sievePrimes N, f s = g s) : signedSieve N f = signedSieve N g := by
  unfold signedSieve
  apply Finset.sum_congr rfl
  intro h hh
  have hs : h ⊆ sievePrimes N := (Finset.mem_powerset.mp hh).trans Finset.subset_union_left
  congr 1
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·-·) (hfg h hs)
    apply Finset.sum_congr rfl
    intro p hp
    exact hfg _ (Finset.insert_subset (Finset.mem_union_right _ hp) hs)
  · apply Finset.sum_congr rfl
    intro t ht
    exact hfg _ (Finset.union_subset hs ((Finset.mem_powersetCard.mp ht).1.trans Finset.subset_union_right))

theorem signedSieve_add {N : ℕ} (f g : Finset ℕ → ℂ) :
    signedSieve N (fun s => f s + g s) = signedSieve N f + signedSieve N g := by
  unfold signedSieve
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  ring

theorem small_prime {N p : ℕ} (hp : p ∈ sievePrimes N) :
    Nat.Prime p ∧ p ≤ 53 ∧ ¬p ∣ N := by
  have hhead : ∀ q ∈ headPrimes, Nat.Prime q ∧ q ≤ 53 := by decide +kernel
  have htail : ∀ q ∈ tailPrimes, Nat.Prime q ∧ q ≤ 53 := by decide +kernel
  rcases Finset.mem_union.mp hp with h | h
  · obtain ⟨hm,hd⟩ := Finset.mem_filter.mp h
    exact ⟨(hhead _ hm).1,(hhead _ hm).2,hd⟩
  · obtain ⟨hm,hd⟩ := Finset.mem_filter.mp h
    exact ⟨(htail _ hm).1,(htail _ hm).2,hd⟩

def nonprincipalResidue (N n d : ℕ) : ℂ :=
  if hd : d=0 then 0 else
    letI : NeZero d := ⟨hd⟩
    (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ d)),
      star (χ (N:ZMod d)) * χ (n:ZMod d)) / (d.totient:ℂ)

theorem split_residue {d N n : ℕ} (hd : d ≠ 0) (hN : N.Coprime d) (hn : n.Coprime d) :
    characterResidue N n d = 1/(d.totient:ℂ) + nonprincipalResidue N n d := by
  let : NeZero d := ⟨hd⟩
  have hu := (ZMod.isUnit_iff_coprime N d).mpr hN
  have hv := (ZMod.isUnit_iff_coprime n d).mpr hn
  simp only [characterResidue,nonprincipalResidue,dite_eq_right hd,←add_div]
  congr 1
  have h := Finset.add_sum_erase (s:=Finset.univ)
    (fun χ : DirichletCharacter ℂ d => star (χ (N:ZMod d))*χ (n:ZMod d))
    (Finset.mem_univ 1)
  simp only [MulChar.one_apply hu,MulChar.one_apply hv,star_one,one_mul] at h
  exact h.symm

private def density (p : ℕ) : ℚ := 1/((p:ℚ)-1)

private theorem density_totient (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    1/((modulus s).totient:ℂ) = ∏ p ∈ s, (density p:ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    have hpr := hs p (Finset.mem_insert_self p s)
    have hrest := fun q (hq : q ∈ s) => hs q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hpr (hrest q hq)).mpr (fun he => hp (he ▸ hq))
    rw [show modulus (insert p s) = p * modulus s by simp [modulus,hp],
      Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,one_div,mul_inv,
      ←one_div ((modulus s).totient:ℂ),ih hrest,Finset.prod_insert hp]
    congr 1
    simp [density,Nat.cast_sub hpr.one_le]

theorem totient_modulus (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((modulus s).totient:ℂ) = ∏ p ∈ s, ((p:ℂ)-1) := by
  have h := congrArg Inv.inv (density_totient s hs)
  simpa [density,one_div,←Finset.prod_inv_distrib] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pair_expansion : ∀ s ∈ tailPrimes.powerset,
    (∑ t ∈ s.powersetCard 2, ∏ p ∈ t, density p) =
      ∑ p ∈ s, ∑ q ∈ s.filter (p < ·), density p*density q := by decide +kernel

/-- The coefficient multiplying the principal sequence is precisely the
finite-factor expression authenticated by principal_factor_bound. -/
theorem principal_coefficient (N : ℕ) :
    signedSieve N (fun s => 1 / ((modulus s).totient:ℂ)) = (localPrincipal N:ℂ) := by
  let H := retained headPrimes N
  let T := retained tailPrimes N
  let g := fun p => (density p:ℂ)
  let pairs := ∑ t ∈ T.powersetCard 2, ∏ p ∈ t, g p
  have hd : Disjoint H T := by
    have hd' : Disjoint headPrimes tailPrimes := by decide +kernel
    exact hd'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hf := signedSieve_congr (N:=N) (f:=fun s => 1/((modulus s).totient:ℂ))
    (g:=fun s => ∏ p ∈ s, g p) (fun s hs => density_totient s (fun p hp => (small_prime (hs hp)).1))
  rw [hf]
  have hfac (h : Finset ℕ) (hm : h ∈ H.powerset) :
      (∏ p ∈ h, g p) - (∑ p ∈ T, ∏ q ∈ insert p h, g q) +
        (∑ t ∈ T.powersetCard 2, ∏ p ∈ h ∪ t, g p) =
      (∏ p ∈ h, g p) * (1 - (∑ p ∈ T, g p) + pairs) := by
    have hh := Finset.mem_powerset.mp hm
    have hi (p) (hp : p ∈ T) : p ∉ h := fun h => Finset.disjoint_left.mp hd (hh h) hp
    have hu (t) (ht : t ∈ T.powersetCard 2) : Disjoint h t :=
      hd.mono hh (Finset.mem_powersetCard.mp ht).1
    have e1 := Finset.sum_congr (s₁:=T) (s₂:=T) rfl (fun p hp => Finset.prod_insert (f:=g) (hi p hp))
    have e2 := Finset.sum_congr (s₁:=T.powersetCard 2) (s₂:=T.powersetCard 2) rfl
      (fun t ht => Finset.prod_union (f:=g) (hu t ht))
    rw [e1,e2,←Finset.sum_mul,←Finset.mul_sum]
    dsimp [pairs]
    ring
  have hneg (h : Finset ℕ) : (-1:ℂ)^h.card * (∏ p ∈ h, g p) = ∏ p ∈ h, -g p := by
    simp [Finset.prod_neg]
  have hhead := Finset.prod_one_add (f:=fun p => -g p) H
  have htail := pair_expansion T (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have hpair : pairs = ∑ p ∈ T, ∑ q ∈ T.filter (p < ·), g p*g q := by
    dsimp [pairs,g]
    exact_mod_cast htail
  unfold signedSieve
  change (∑ h ∈ H.powerset, (-1:ℂ)^h.card * _) = _
  calc
    _ = (∑ h ∈ H.powerset, ∏ p ∈ h, -g p) * (1 - (∑ p ∈ T, g p) + pairs) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h hh
      rw [hfac h hh,←mul_assoc,hneg]
    _ = _ := by
      rw [←hhead,hpair]
      change _ = ((((∏ p ∈ H, (1-density p)) *
        (1 - (∑ p ∈ T, density p) + ∑ p ∈ T, ∑ q ∈ T.filter (p < ·), density p*density q) : ℚ):ℝ):ℂ)
      push_cast
      simp [g,sub_eq_add_neg]

theorem sieve_principal_split (N n : ℕ) (hn : n ≤ N)
    (hfree : ∀ p ∈ sievePrimes N, ¬p ∣ n) :
    (sieveWeight N (N-n):ℂ) = (localPrincipal N:ℂ) +
      signedSieve N (fun s => nonprincipalResidue N n (modulus s)) := by
  rw [sieve_character_expansion N n hn,←principal_coefficient,←signedSieve_add]
  apply signedSieve_congr
  intro s hs
  have hp := fun p (h : p ∈ s) => small_prime (hs h)
  have hpos : 0 < modulus s := Finset.prod_pos fun p h => (hp p h).1.pos
  apply split_residue hpos.ne'
  · exact Nat.coprime_prod_right_iff.mpr fun p h => ((hp p h).1.coprime_iff_not_dvd.mpr (hp p h).2.2).symm
  · exact Nat.coprime_prod_right_iff.mpr fun p h => ((hp p h).1.coprime_iff_not_dvd.mpr (hfree p (hs h))).symm

private theorem large_of_log {p : ℕ} (hp : Nat.Prime p) (hl : 65/16 < Real.log p) :
    53 < p := by
  have h₁ : (2.71:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ := pow_lt_pow_left₀ h₁ (by norm_num : (0:ℝ) ≤ 2.71) (by decide : 4 ≠ 0)
  rw [←Real.exp_nat_mul] at h₂
  have h₃ := Real.exp_le_exp.mpr (show ((4:ℕ):ℝ)*1 ≤ 65/16 by norm_num)
  have h₄ := (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp hl
  norm_num at h₂
  exact_mod_cast (show (53:ℝ) < p by linarith)

private theorem window_lower {left u : ℝ} (hw : longWindow left u ≠ 0) : 65/16 < u := by
  by_contra! h
  have ht : (u-(243/16-0.1))/0.1 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  exact hw (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ht)))

def amplitude (N : ℕ) (t : Triple) : ℝ :=
  Real.log N * LowerSwitch.switchedWeight ((product t:ℝ)/N) *
    longWindow (shortLeft t.1) (Real.log t.2.1) *
    longWindow (shortLeft t.1) (Real.log t.2.2) / 4

def principalMass (N : ℕ) : ℝ := ∑ t ∈ enlargedTriples N, amplitude N t

def characterError (N : ℕ) : ℂ := ∑ t ∈ enlargedTriples N, (amplitude N t:ℂ) *
  signedSieve N (fun s => nonprincipalResidue N (product t) (modulus s))

theorem amplitude_coprime {N : ℕ} {t : Triple} (ht : t ∈ enlargedTriples N)
    (ha : amplitude N t ≠ 0) : ∀ p ∈ sievePrimes N, ¬p ∣ product t := by
  obtain ⟨hq,hr,hs,_,hql,_⟩ := (Finset.mem_filter.mp ht).2
  have h₁ : longWindow (shortLeft t.1) (Real.log t.2.1) ≠ 0 :=
    fun h => ha (by simp [amplitude,h])
  have h₂ : longWindow (shortLeft t.1) (Real.log t.2.2) ≠ 0 :=
    fun h => ha (by simp [amplitude,h])
  intro p hp hd
  obtain ⟨hp₁,hp₂,_⟩ := small_prime hp
  have hq' := large_of_log hq hql
  have hr' := large_of_log hr (window_lower h₁)
  have hs' := large_of_log hs (window_lower h₂)
  rcases hp₁.dvd_mul.mp hd with hqr | hu
  · rcases hp₁.dvd_mul.mp hqr with hu | hu
    · have heq := (Nat.prime_dvd_prime_iff_eq hp₁ hq).mp hu
      omega
    · have heq := (Nat.prime_dvd_prime_iff_eq hp₁ hr).mp hu
      omega
  · have heq := (Nat.prime_dvd_prime_iff_eq hp₁ hs).mp hu
    omega

/-- For the actual ordered prime sequence the principal coefficient multiplies
a single real mass. Every other contribution is a nonprincipal character
evaluated on the modulus of the corresponding retained sieve mask. -/
theorem enlargedSum_eq (N : ℕ) : (enlargedSum N:ℂ) =
    (principalMass N:ℂ)*(localPrincipal N:ℂ) + characterError N := by
  unfold enlargedSum principalMass characterError
  push_cast
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hprod := (Finset.mem_filter.mp ht).2.2.2.2.1
  have he : enlargedTerm N t = amplitude N t * sieveWeight N (N-product t) := by
    unfold enlargedTerm amplitude
    ring
  rw [he,Complex.ofReal_mul,←mul_add]
  by_cases ha : amplitude N t = 0
  · simp [ha]
  exact congrArg _ (sieve_principal_split _ _ hprod.le (amplitude_coprime ht ha))

end
end ChenSections.LowerSwitchedProofProjection
