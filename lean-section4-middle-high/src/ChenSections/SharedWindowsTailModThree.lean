import ChenSections.UpperBranchRawAP

namespace ChenSections.TailConductor

open Finset Real UpperProduct UpperErrorLowCharacter UpperBranchRawAP
open scoped Classical

/-- The two reduced classes modulo three recover the common prime-counting
center, with the single prime three contributing the endpoint constant. -/
theorem prime_center_from_mod_three {center : ℝ → ℝ} (hAP : UniformAP center) (N : ℕ)
    (hN : 0 < N) (hL : 4600 ≤ log N) :
    |((primesAtMost N).card:ℝ) - center N| ≤ 0.34*√N*log N+1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h9 : (9:ℝ) ≤ N := by linarith [log_le_sub_one_of_pos hn]
  let s := primesAtMost (N:ℝ)
  let a := residueSlice s (1:ZMod 3)
  let b := residueSlice s (-1:ZMod 3)
  have hp (p : ℕ) (h : p ∈ s) : p.Prime := (mem_filter.mp h).2
  have hdis : Disjoint a b := by
    apply disjoint_left.mpr
    intro p ha hb
    have h₁ : (p:ZMod 3) = 1 := (mem_filter.mp ha).2
    have h₂ : (p:ZMod 3) = -1 := (mem_filter.mp hb).2
    exact (by decide : (1:ZMod 3) ≠ -1) (h₁.symm.trans h₂)
  have heq : a ∪ b = s.erase 3 := by
    ext p; constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hs,hr⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun e => by subst p; exact (by decide : (3:ZMod 3) ≠ 1) hr,hs⟩
      · obtain ⟨hs,hr⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun e => by subst p; exact (by decide : (3:ZMod 3) ≠ -1) hr,hs⟩
    · intro h
      obtain ⟨hn3,hs⟩ := mem_erase.mp h
      have hz : (p:ZMod 3) ≠ 0 := by
        intro hz
        have hm : Nat.ModEq 3 p 0 := by
          have he : (p:ZMod 3) = ((0:ℕ):ZMod 3) := by simpa only [Nat.cast_zero] using hz
          rwa [ZMod.natCast_eq_natCast_iff] at he
        have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by simpa only [Nat.ModEq,Nat.zero_mod] using hm)
        have hd' := (Nat.dvd_prime (hp p hs)).mp hd
        omega
      have hall : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
      exact mem_union.mpr ((hall _ hz).imp (fun e => mem_filter.mpr ⟨hs,e⟩) (fun e => mem_filter.mpr ⟨hs,e⟩))
  have h3n : (3:ℕ) ≤ N := by exact_mod_cast (show (3:ℝ) ≤ N by linarith)
  have h3 : 3 ∈ s := by simpa [s,primesAtMost,Nat.prime_three] using h3n
  have hcard : (a.card:ℝ)+b.card+1 = (s.card:ℝ) := by
    exact_mod_cast (show a.card+b.card+1 = s.card by
      rw [←Finset.card_union_of_disjoint hdis,heq,Finset.card_erase_add_one h3])
  have hr (u : (ZMod 3)ˣ) : |((residueSlice s (u:ZMod 3)).card:ℝ)-center N/2| ≤ 0.17*√N*log N := by
    have h := hAP N 3 (by linarith) hn (by decide) (by norm_num; exact_mod_cast h9) u
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (UpperErrors.qPlus_upper_range _ hL).le (sqrt_nonneg _)) (by linarith))
  have h₁ : |(a.card:ℝ)-center N/2| ≤ _ := hr 1
  have h₂ : |(b.card:ℝ)-center N/2| ≤ _ := hr (-1)
  change |(s.card:ℝ)-center N| ≤ _
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end ChenSections.TailConductor
