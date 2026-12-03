import OrdinaryHighTermError

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000

private theorem ordinaryPrimitiveFamily_pole (N mark inner : ℕ) [NeZero inner] :
    (∑ χ ∈ primitiveFamily inner,
      (@ite ℂ (χ = 1) (Classical.propDecidable _) ((N : ℂ) / 6) 0) / (mark.totient : ℂ)) =
      if inner = 1 then (N : ℂ) / 6 / (mark.totient : ℂ) else 0 := by
  have membership : (1 : DirichletCharacter ℂ inner) ∈ primitiveFamily inner ↔ inner = 1 := by
    simp only [primitiveFamily, Finset.mem_filter, Finset.mem_univ, true_and, DirichletCharacter.isPrimitive_def]
    have conductor : (1 : DirichletCharacter ℂ inner).conductor = 1 :=
      ((1 : DirichletCharacter ℂ inner).eq_one_iff_conductor_eq_one).1 rfl
    rw [conductor, eq_comm]
  by_cases principal : inner = 1
  · rw [if_pos principal, Finset.sum_eq_single (1 : DirichletCharacter ℂ inner)]
    · simp
    · intro χ _ different
      simp [different]
    · exact fun absent => False.elim (absent (membership.mpr principal))
  · rw [if_neg principal]
    apply Finset.sum_eq_zero
    intro χ member
    have different : χ ≠ 1 := fun same => principal (membership.mp (same ▸ member))
    simp [different]

theorem ordinaryHighCenteredPhysicalCenter_eq (N mark : ℕ) (selected : Finset ℕ)
    (large : ∀ p ∈ ordinaryHighActiveHead N ∪ selected, 3 ≤ p) :
    ordinaryHighCenteredPhysicalCenter N mark selected =
      if selected = ∅ then (ordinaryHighActiveHeadVolume N : ℂ) * ((N : ℂ) / 6 / (mark.totient : ℂ)) else 0 := by
  let head := ordinaryHighActiveHead N
  unfold ordinaryHighCenteredPhysicalCenter
  have identify (support : Finset ℕ) (included : support ⊆ head ∪ selected) :
      modulus support = 1 ↔ support = ∅ := by
    constructor
    · intro equality
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p member
      have divides : p ∣ modulus support := Finset.dvd_prod_of_mem id member
      have lower := large p (included member)
      rw [equality, Nat.dvd_one] at divides
      omega
    · rintro rfl
      simp [modulus]
  have sub (conductor : Finset ℕ) (member : conductor ∈ head.powerset) :
      conductor ∪ selected ⊆ head ∪ selected :=
    Finset.union_subset_union (Finset.mem_powerset.mp member) (by rfl)
  have poles (conductor : Finset ℕ) (member : conductor ∈ head.powerset) :
      (∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
          (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ)) =
        if conductor ∪ selected = ∅ then (N : ℂ) / 6 / (mark.totient : ℂ) else 0 := by
    have modulusPositive : 0 < modulus (conductor ∪ selected) := Finset.prod_pos fun p eligible => by
      have := large p (sub conductor member eligible)
      omega
    have nonzero : NeZero (modulus (conductor ∪ selected)) := ⟨modulusPositive.ne'⟩
    have eq := @ordinaryPrimitiveFamily_pole N mark (modulus (conductor ∪ selected)) nonzero
    by_cases empty : conductor ∪ selected = ∅
    · exact eq.trans ((ite_eq_left ((identify _ (sub conductor member)).mpr empty)).trans (ite_eq_left empty).symm)
    · exact eq.trans ((ite_eq_right (fun unit => empty ((identify _ (sub conductor member)).mp unit))).trans
        (ite_eq_right empty).symm)
  by_cases noSelection : selected = ∅
  · rw [if_pos noSelection, Finset.sum_eq_single (∅ : Finset ℕ)]
    · rw [poles _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
      simp [noSelection, ordinaryHighHeadExpansionCoefficient, ordinaryHighActiveHead, ordinaryHighSpectrumHead,
        ordinaryHighActiveHeadVolume, ordinaryPrimeDensity]
    · intro conductor member different
      rw [poles _ member]
      simp [noSelection, different]
    · simp
  · rw [if_neg noSelection]
    apply Finset.sum_eq_zero
    intro conductor member
    rw [poles _ member]
    have notEmpty : conductor ∪ selected ≠ ∅ := fun equality =>
      noSelection (Finset.eq_empty_of_forall_notMem (fun p inside =>
        Finset.notMem_empty p (equality ▸ Finset.mem_union_right conductor inside)))
    simp [notEmpty]

#print axioms ordinaryHighCenteredPhysicalCenter_eq

end

end UnifiedSievePilot
