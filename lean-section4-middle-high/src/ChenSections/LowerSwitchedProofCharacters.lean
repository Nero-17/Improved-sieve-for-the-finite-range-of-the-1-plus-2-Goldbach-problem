import ChenSections.LowerSwitchedProof
import ChenSections.LowerSwitchedProofMellin
import ChenSections.PrimitiveCharacters
import Mathlib.Data.Nat.GCD.BigOperators

/-! The upper weight of the ordered sequence expanded over its actual
squarefree moduli, with the residue indicator supplied by Dirichlet characters. -/

namespace ChenSections.LowerSwitchedProofCharacters

open LowerSwitchedProof
open scoped BigOperators Classical
noncomputable section

private def flag (m : ℕ) (s : Finset ℕ) : ℂ := if ∀ p ∈ s, p ∣ m then 1 else 0

def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def signedSieve (N : ℕ) (f : Finset ℕ → ℂ) : ℂ :=
  let H := retained headPrimes N
  let T := retained tailPrimes N
  ∑ h ∈ H.powerset, (-1:ℂ)^h.card *
    (f h - (∑ p ∈ T, f (insert p h)) + ∑ t ∈ T.powersetCard 2, f (h ∪ t))

private theorem flag_union (m : ℕ) (s t : Finset ℕ) :
    flag m (s ∪ t) = flag m s * flag m t := by
  have hc : (∀ p ∈ s ∪ t, p ∣ m) ↔ (∀ p ∈ s, p ∣ m) ∧ (∀ p ∈ t, p ∣ m) := by
    simp only [Finset.mem_union]
    grind
  simp only [flag,hc]
  by_cases hs : ∀ p ∈ s, p ∣ m
  · by_cases ht : ∀ p ∈ t, p ∣ m
    · rw [ite_eq_left ⟨hs,ht⟩,ite_eq_left hs,ite_eq_left ht,mul_one]
    · rw [ite_eq_right (fun h => ht h.2),ite_eq_right ht,mul_zero]
  · rw [ite_eq_right (fun h => hs h.1),ite_eq_right hs,zero_mul]

private theorem flag_insert (m p : ℕ) (s : Finset ℕ) :
    flag m (insert p s) = flag m s * (if p ∣ m then 1 else 0) := by
  rw [show insert p s = s ∪ {p} by ext q; simp, flag_union]
  simp [flag]

private theorem hits_eq (s : Finset ℕ) (N m : ℕ) :
    (retained s N).filter (fun q => q ∣ m) = hits s N m := by ext q; simp [retained,hits,and_assoc]

private theorem head_sum (s : Finset ℕ) (m : ℕ) :
    (∑ h ∈ s.powerset, (-1:ℂ)^h.card * flag m h) =
      if (s.filter (fun p => p ∣ m)).Nonempty then 0 else 1 := by
  let A := s.filter (fun p => p ∣ m)
  have ha : s.powerset.filter (fun t => ∀ p ∈ t, p ∣ m) = A.powerset := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro h p hp
      exact Finset.mem_filter.mpr ⟨h.1 hp,h.2 p hp⟩
    · intro h
      exact ⟨fun p hp => (Finset.mem_filter.mp (h hp)).1,
        fun p hp => (Finset.mem_filter.mp (h hp)).2⟩
  simp only [flag,mul_ite,mul_one,mul_zero,← Finset.sum_filter,ha]
  have hs := Finset.prod_one_add (f:=fun _ : ℕ => (-1:ℂ)) A
  simp only [Finset.prod_const,add_neg_cancel] at hs
  rw [← hs]
  by_cases h : A.Nonempty
  · simp [A] at h ⊢
    simp [zero_pow (Finset.card_ne_zero.mpr h), h]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    change (0:ℂ)^A.card = if A.Nonempty then 0 else 1
    simp [he]

private theorem pair_sum (s : Finset ℕ) (m : ℕ) :
    (∑ t ∈ s.powersetCard 2, flag m t) =
      (((s.filter (fun p => p ∣ m)).card.choose 2 : ℕ):ℂ) := by
  have hh : (s.powersetCard 2).filter (fun t => ∀ p ∈ t, p ∣ m) =
      (s.filter (fun p => p ∣ m)).powersetCard 2 := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hn⟩,h⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hs hp,h p hp⟩,hn⟩
    · rintro ⟨hs,hn⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hs hp)).1,hn⟩,
        fun p hp => (Finset.mem_filter.mp (hs hp)).2⟩
  simp [flag, Finset.sum_boole, hh, Finset.card_powersetCard]

theorem sieve_expansion (N m : ℕ) : signedSieve N (flag m) = (sieveWeight N m:ℂ) := by
  let H := retained headPrimes N
  let T := retained tailPrimes N
  have hlin (h : Finset ℕ) :
      flag m h - (∑ p ∈ T, flag m (insert p h)) + (∑ t ∈ T.powersetCard 2, flag m (h ∪ t)) =
      flag m h * (1 - ((hits tailPrimes N m).card:ℂ) +
              ((hits tailPrimes N m).card.choose 2 :ℂ)) := by
    simp_rw [flag_insert,flag_union]
    rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,pair_sum]
    change _ - _ * (((retained tailPrimes N).filter (fun p => p ∣ m)).card:ℂ) + _ = _
    rw [hits_eq]
    ring
  unfold signedSieve
  change (∑ h ∈ H.powerset, (-1:ℂ)^h.card *
    (flag m h - (∑ p ∈ T, flag m (insert p h)) + ∑ t ∈ T.powersetCard 2, flag m (h ∪ t))) = _
  simp_rw [hlin,←mul_assoc]
  rw [←Finset.sum_mul,head_sum]
  unfold H
  rw [hits_eq]
  unfold sieveWeight
  split <;> simp

theorem modulus_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (m : ℕ) :
    modulus s ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  constructor
  · intro hd p hp
    exact dvd_trans (Finset.dvd_prod_of_mem id hp) hd
  · induction s using Finset.induction_on with
    | empty => simp [modulus]
    | @insert a s ha ih =>
      intro hh
      have hp := hs a (Finset.mem_insert_self a s)
      have hc : a.Coprime (modulus s) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p hpm
        exact (Nat.coprime_primes hp (hs p (Finset.mem_insert_of_mem hpm))).mpr
          (fun he => ha (he ▸ hpm))
      rw [modulus,Finset.prod_insert ha]
      exact hc.mul_dvd_of_dvd_of_dvd (hh _ (Finset.mem_insert_self _ _))
        (ih (fun p h => hs p (Finset.mem_insert_of_mem h))
          (fun p h => hh p (Finset.mem_insert_of_mem h)))

/-- The group-character formula is evaluated only at positive squarefree
moduli below. The value at modulus zero makes the function total. -/
def characterResidue (N n d : ℕ) : ℂ :=
  if hd : d=0 then 0 else
    letI : NeZero d := ⟨hd⟩
    (∑ χ : DirichletCharacter ℂ d,
      star (χ (N : ZMod d)) * χ (n : ZMod d)) / (d.totient:ℂ)

theorem character_residue_exact {N n d : ℕ} (hd : d ≠ 0) (hc : N.Coprime d) (hn : n ≤ N) :
    characterResidue N n d = if d ∣ N-n then 1 else 0 := by
  let : NeZero d := ⟨hd⟩
  have hunit := (ZMod.isUnit_iff_coprime N d).mpr hc
  have he : ((N:ZMod d) = (n:ZMod d)) ↔ d ∣ N-n := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd,← Int.natCast_sub hn]
    exact_mod_cast Iff.rfl
  have hphi : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'
  simp only [characterResidue,dite_eq_right hd]
  have hstar (χ : DirichletCharacter ℂ d) : star (χ (N:ZMod d)) = χ (N:ZMod d)⁻¹ := by
    rw [←MulChar.star_apply,MulChar.star_eq_inv,MulChar.inv_apply_eq_inv']
    have hc' : χ (N:ZMod d) * χ (N:ZMod d)⁻¹ = 1 := by
      rw [←map_mul,ZMod.mul_inv_of_unit _ hunit,map_one]
    exact inv_eq_of_mul_eq_one_right hc'
  simp_rw [hstar]
  simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit,he]
  split <;> simp [hphi]

private theorem retained_valid {s : Finset ℕ} {N : ℕ}
    (h : s ⊆ retained headPrimes N ∪ retained tailPrimes N) :
    (∀ p ∈ s, Nat.Prime p ∧ ¬p ∣ N) := by
  have hh : ∀ p ∈ headPrimes, Nat.Prime p := by decide +kernel
  have ht : ∀ p ∈ tailPrimes, Nat.Prime p := by decide +kernel
  intro p hp
  rcases Finset.mem_union.mp (h hp) with h | h
  · exact ⟨hh _ (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  · exact ⟨ht _ (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

private theorem flag_character {N n : ℕ} {s : Finset ℕ} (hn : n ≤ N)
    (hs : s ⊆ retained headPrimes N ∪ retained tailPrimes N) :
    flag (N-n) s = characterResidue N n (modulus s) := by
  have hvalid := retained_valid hs
  have hd : 0 < modulus s := Finset.prod_pos fun p hp => (hvalid p hp).1.pos
  have hc : N.Coprime (modulus s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((hvalid p hp).1.coprime_iff_not_dvd.mpr (hvalid p hp).2).symm
  simp only [character_residue_exact hd.ne' hc hn,modulus_dvd_iff _ (fun p hp => (hvalid p hp).1),flag]

/-- Full finite-character decomposition of the actual sieve on N−n. -/
theorem sieve_character_expansion (N n : ℕ) (hn : n ≤ N) :
    (sieveWeight N (N-n):ℂ) = signedSieve N (fun s => characterResidue N n (modulus s)) := by
  rw [← sieve_expansion]
  unfold signedSieve
  apply Finset.sum_congr rfl
  intro h hh
  have hsub : h ⊆ retained headPrimes N ∪ retained tailPrimes N :=
    (Finset.mem_powerset.mp hh).trans Finset.subset_union_left
  congr 1
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·-·)
    · exact flag_character hn hsub
    · apply Finset.sum_congr rfl
      intro p hp
      exact flag_character hn (Finset.insert_subset (Finset.mem_union_right _ hp) hsub)
  · apply Finset.sum_congr rfl
    intro t ht
    exact flag_character hn (Finset.union_subset hsub
      ((Finset.mem_powersetCard.mp ht).1.trans Finset.subset_union_right))

end
end ChenSections.LowerSwitchedProofCharacters
