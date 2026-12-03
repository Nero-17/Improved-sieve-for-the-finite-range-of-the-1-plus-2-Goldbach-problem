import SprintTailTerminalPhysical
import SprintOrdinaryAPPrice
import OrdinaryHighHeadMoments

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SectionFourProgression
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

private theorem terminal_modulus_eq_one {support : Finset ℕ} (prime : ∀ p ∈ support, p.Prime) :
    modulus support = 1 ↔ support = ∅ := by
  constructor
  · intro one
    by_contra nonempty
    obtain ⟨p, member⟩ := nonempty_iff_ne_empty.mpr nonempty
    exact (prime p member).not_dvd_one (one ▸ Finset.dvd_prod_of_mem id member)
  · rintro rfl
    simp [modulus]

private theorem terminal_primitivePole {N : ℕ} {support : Finset ℕ} (prime : ∀ p ∈ support, p.Prime) :
    (∑ χ ∈ primitiveFamily (modulus support),
      star (χ (N : ZMod (modulus support))) * (if χ = 1 then (N : ℂ) / 6 else 0)) =
      if support = ∅ then (N : ℂ) / 6 else 0 := by
  by_cases empty : support = ∅
  · subst support
    rw [ite_eq_left rfl]
    change (∑ χ ∈ primitiveFamily 1,
      star (χ (N : ZMod 1)) *
        (@ite ℂ (χ = 1) (Classical.propDecidable _) ((N : ℂ) / 6) 0)) = (N : ℂ) / 6
    have principal : (1 : DirichletCharacter ℂ 1) ∈ primitiveFamily 1 := by
      exact mem_filter.mpr ⟨mem_univ _, DirichletCharacter.conductor_one⟩
    rw [sum_eq_single 1]
    · have unit : IsUnit (N : ZMod 1) := by rw [Subsingleton.elim (N : ZMod 1) 1]; exact isUnit_one
      have oneValue : (1 : DirichletCharacter ℂ 1) (N : ZMod 1) = 1 := MulChar.one_apply unit
      rw [oneValue, star_one, one_mul, ite_eq_left rfl]
    · intro χ _ different
      rw [ite_eq_right different, mul_zero]
    · exact fun no => (no principal).elim
  · rw [if_neg empty]
    let _ : NeZero (modulus support) := ⟨(prod_pos fun p member => (prime p member).pos).ne'⟩
    apply sum_eq_zero
    intro χ χMember
    have primitive : χ.IsPrimitive := (mem_filter.mp χMember).2
    have nonprincipal : χ ≠ 1 := by
      intro one
      rw [DirichletCharacter.isPrimitive_def, one, DirichletCharacter.conductor_one] at primitive
      exact empty ((terminal_modulus_eq_one prime).mp primitive.symm)
    simp [nonprincipal]

theorem sprintTailTerminal_headVolume_eq (N : ℕ) :
    ordinaryHeadVolume N = ∏ p ∈ ordinaryActiveHead N, (1 - ordinaryPrimeDensity p) := by
  rw [ordinaryAPHeadVolume_eq_active]
  apply prod_congr rfl
  intro p hp
  have facts := mem_filter.mp hp
  rw [sprintTailTerminal_activeDensity ((mem_ordinaryHeadPrimes_iff p).mp facts.1).1 facts.2]

set_option maxHeartbeats 1800000 in
/-- The centered physical column groups by true primitive conductor after
the same input primes have been removed from all child progressions. -/
theorem sprintTailTerminal_centeredError_eq_CRT {N : ℕ} (bases selected : Finset ℕ)
    (separate : Disjoint (ordinaryActiveHead N) selected)
    (supported : ordinaryActiveHead N ∪ selected ⊆ bases)
    (valid : ∀ p ∈ ordinaryActiveHead N ∪ selected, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N) :
    sprintTailTerminalCenteredError N bases selected =
      ∑ conductor ∈ (ordinaryActiveHead N).powerset,
        (ordinaryHighHeadExpansionCoefficient (ordinaryActiveHead N) conductor : ℂ) *
          (-1 : ℂ) ^ (conductor ∪ selected).card *
        ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
          star (χ (N : ZMod (modulus (conductor ∪ selected)))) *
            (prunedQuadraticColumn N (modulus (conductor ∪ selected)) bases χ -
              if χ = 1 then (N : ℂ) / 6 else 0) := by
  let head := ordinaryActiveHead N
  let inputs := sprintTailTerminalInputs N bases
  let weight (n : ℕ) := (ordinaryMangoldtWeight N n : ℂ)
  have active : N.Coprime (modulus (head ∪ selected)) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((valid p hp).1.coprime_iff_not_dvd.mpr (valid p hp).2.2).symm
  have every (n : ℕ) (membership : n ∈ inputs) :
      n ≤ N ∧ n.Coprime (modulus (head ∪ selected)) := by
    obtain ⟨inRange, _, retained⟩ := mem_filter.mp membership
    exact ⟨(mem_range.mp inRange).le, Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((valid p hp).1.coprime_iff_not_dvd.mpr (retained p (supported hp))).symm⟩
  have raw := ordinaryHighCenteredColumns_eq inputs weight head selected separate
    (fun p hp => (valid p hp).1) (fun p hp => (valid p (mem_union_left _ hp)).2.1) active every
  have column (conductor : Finset ℕ) (χ : DirichletCharacter ℂ (modulus conductor)) :
      (∑ n ∈ inputs, weight n *
        (star (χ ((N : ℤ) : ZMod (modulus conductor))) * χ ((n : ℤ) : ZMod (modulus conductor)))) =
      star (χ (N : ZMod (modulus conductor))) * prunedQuadraticColumn N (modulus conductor) bases χ := by
    rw [← ordinaryPrunedCharacterSum_eq]
    unfold ordinaryPrunedCharacterSum
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [Int.cast_natCast]
    unfold weight
    ring
  have principal :
      (∑ conductor ∈ head.powerset,
        (ordinaryHighHeadExpansionCoefficient head conductor : ℂ) * (-1 : ℂ)^(conductor ∪ selected).card *
          ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
            star (χ (N : ZMod (modulus (conductor ∪ selected)))) *
              (if χ = 1 then (N : ℂ) / 6 else 0)) =
        sprintTailTerminalPrincipal N selected := by
    have simplifyPole (conductor : Finset ℕ) (belongs : conductor ∈ head.powerset) :
        (∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
          star (χ (N : ZMod (modulus (conductor ∪ selected)))) *
            (if χ = 1 then (N : ℂ) / 6 else 0)) =
          if conductor ∪ selected = ∅ then (N : ℂ) / 6 else 0 :=
      terminal_primitivePole (fun p hp => (valid p
        (union_subset_union (mem_powerset.mp belongs) (by rfl) hp)).1)
    by_cases empty : selected = ∅
    · subst selected
      rw [sum_eq_single ∅]
      · rw [simplifyPole _ (mem_powerset.mpr (empty_subset _))]
        simp [sprintTailTerminalPrincipal, ordinaryHighHeadExpansionCoefficient, sprintTailTerminal_headVolume_eq, head]
        ring
      · intro conductor belongs large
        rw [simplifyPole _ belongs]
        simp [large]
      · simp
    · unfold sprintTailTerminalPrincipal
      rw [if_neg empty]
      apply sum_eq_zero
      intro conductor belongs
      rw [simplifyPole _ belongs, if_neg (fun emptyUnion => empty (union_eq_empty.mp emptyUnion).2), mul_zero]
  unfold sprintTailTerminalCenteredError sprintTailTerminalCentered
  rw [raw]
  conv_lhs => simp only [column]
  rw [← principal, ← sum_sub_distrib]
  apply sum_congr rfl
  intro conductor _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun χ _ => by ring)

#print axioms sprintTailTerminal_centeredError_eq_CRT

end

end UnifiedSievePilot
