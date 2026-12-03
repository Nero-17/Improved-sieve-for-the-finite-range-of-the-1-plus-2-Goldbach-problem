import SprintChordCenteredTerm
import SprintCentralOrdinaryMarkedCharacter

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

private theorem tailHeadExpansionCoefficient_nonneg (head conductor : Finset ℕ) (included : conductor ⊆ head)
    (large : ∀ p ∈ head, 3 ≤ p) :
    0 ≤ ordinaryHighHeadExpansionCoefficient head conductor := by
  apply mul_nonneg (Finset.prod_nonneg ?_) (Finset.prod_nonneg ?_)
  · intro p member
    have bound : (3 : ℝ) ≤ p := by exact_mod_cast large p member
    have denominator : 0 < (p : ℝ) - 1 := by linarith only [bound]
    exact sub_nonneg.mpr ((div_le_one denominator).2 (by linarith only [bound]))
  · intro p member
    have bound : (3 : ℝ) ≤ p := by exact_mod_cast large p (included member)
    exact div_nonneg zero_le_one (by linarith only [bound])

set_option maxHeartbeats 1000000 in
/-- A.9 applied to the true high marked, pruned Mangoldt term selected
by any finite set of centered factors, and to the constant term. -/
theorem sprintCentralCenteredPhysicalTerm_error_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (markPositive : 0 < mark) (markUnit : N.Coprime mark) (markLogLower : 3 ≤ log (mark : ℝ))
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (secondary : 2 + (4 / 5 : ℝ) * (log (N : ℝ)) ^ 2 + (bases.card : ℝ) * log (N : ℝ) / 4 ≤
      sqrt (N : ℝ) / 16)
    (selected : Finset ℕ)
    (markSeparate : ∀ p ∈ ordinaryHighActiveHead N ∪ selected, mark.Coprime p)
    (level : log ((mark * modulus (ordinaryHighActiveHead N ∪ selected) : ℕ) : ℝ) ≤ (3 / 5) * log (N : ℝ))
    (separate : Disjoint (ordinaryHighActiveHead N) selected)
    (supported : ordinaryHighActiveHead N ∪ selected ⊆ bases)
    (large : ∀ p ∈ ordinaryHighActiveHead N ∪ selected, 3 ≤ p)
    (numberActive : ∀ p ∈ selected, ¬ p ∣ N) :
    ‖sprintChordCenteredPhysicalTerm N mark bases selected - ordinaryHighCenteredPhysicalCenter N mark selected‖ ≤
      (((3 / 2 : ℝ) * (∏ p ∈ selected, ((p : ℝ) - 2))) * sqrt (N : ℝ) * (50 / 193)) *
        (log (mark : ℝ) + log 15 / 2 + ∑ p ∈ selected, log (p : ℝ)) := by
  let head := ordinaryHighActiveHead N
  let volume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
  let scale := sqrt (N : ℝ) * (50 / 193)
  let tailMass := ∏ p ∈ selected, ((p : ℝ) - 2)
  let markLog := log (mark : ℝ) + ∑ p ∈ selected, log (p : ℝ)
  have scaleNonneg : 0 ≤ scale := mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have tailNonneg : 0 ≤ tailMass := by
    apply Finset.prod_nonneg
    intro p inside
    have h : (3 : ℝ) ≤ p := by exact_mod_cast large p (Finset.mem_union_right _ inside)
    linarith only [h]
  have headSupported : head ⊆ ordinaryHighSpectrumHead := Finset.filter_subset _ _
  have headMoments := ordinaryHighActiveHead_moments headSupported
  have eligible (p : ℕ) (inside : p ∈ head ∪ selected) := basesPrime p (supported inside)
  have headLarge (p : ℕ) (inside : p ∈ head) := large p (Finset.mem_union_left _ inside)
  have selectedLogNonneg : 0 ≤ markLog := by
    apply add_nonneg
    · exact Real.log_natCast_nonneg mark
    · exact Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  rw [sprintChordCenteredPhysicalTerm_eq N mark bases selected separate eligible headLarge supported numberActive,
    ordinaryHighCenteredPhysicalCenter, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ conductor ∈ head.powerset,
        volume * tailMass * (scale * (markLog + log (modulus conductor : ℝ))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun conductor conductorMem => ?_)
      have conductorSub := Finset.mem_powerset.mp conductorMem
      have unionSub : conductor ∪ selected ⊆ head ∪ selected := Finset.union_subset_union conductorSub (by rfl)
      have conductorSeparate := separate.mono_left conductorSub
      have unionValid (p : ℕ) (inside : p ∈ conductor ∪ selected) :=
        And.intro (eligible p (unionSub inside)) (large p (unionSub inside))
      have unionActive (p : ℕ) (inside : p ∈ conductor ∪ selected) : ¬ p ∣ N := by
        rcases Finset.mem_union.mp inside with inHead | inTail
        · exact (Finset.mem_filter.mp (conductorSub inHead)).2
        · exact numberActive p inTail
      have trueLog : log (modulus (conductor ∪ selected) : ℝ) =
          log (modulus conductor : ℝ) + ∑ p ∈ selected, log (p : ℝ) := by
        rw [ordinaryCRTLogModulus_eq_primeLogs _ (fun p inside => (unionValid p inside).1),
          Finset.sum_union conductorSeparate, ← ordinaryCRTLogModulus_eq_primeLogs _ (fun p inside =>
            (unionValid p (Finset.mem_union_left _ inside)).1)]
      have every (χ : DirichletCharacter ℂ (modulus (conductor ∪ selected))) :
          ‖sprintChordMarkedCharacterColumn N mark (modulus (conductor ∪ selected)) bases χ -
              (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ)‖ ≤
            scale * (markLog + log (modulus conductor : ℝ)) := by
        have innerPositive : 0 < modulus (conductor ∪ selected) :=
          Finset.prod_pos fun p hp => (unionValid p hp).1.pos
        let _ : NeZero mark := ⟨markPositive.ne'⟩
        let _ : NeZero (modulus (conductor ∪ selected)) := ⟨innerPositive.ne'⟩
        have markerSeparate : mark.Coprime (modulus (conductor ∪ selected)) :=
          Nat.coprime_prod_right_iff.mpr fun p hp => markSeparate p (unionSub hp)
        have numberUnit : N.Coprime (modulus (conductor ∪ selected)) :=
          Nat.coprime_prod_right_iff.mpr fun p hp =>
            ((unionValid p hp).1.coprime_iff_not_dvd.mpr (unionActive p hp)).symm
        have divides : modulus (conductor ∪ selected) ∣ modulus (head ∪ selected) :=
          Finset.prod_dvd_prod_of_subset _ _ _ unionSub
        have allPositive : 0 < mark * modulus (head ∪ selected) := Nat.mul_pos markPositive
          (Finset.prod_pos fun p hp => (eligible p hp).pos)
        have productLe := Nat.le_of_dvd allPositive (Nat.mul_dvd_mul_left mark divides)
        have levelUpper : log ((mark * modulus (conductor ∪ selected) : ℕ) : ℝ) ≤ (3 / 5) * log (N : ℝ) :=
          (log_le_log (Nat.cast_pos.mpr (Nat.mul_pos markPositive innerPositive))
            (by exact_mod_cast productLe)).trans level
        have h := sprintCentralOrdinaryMarkedCharacter_error_GRH lengthLower levelUpper markLogLower
          bases basesPrime secondary markerSeparate markUnit numberUnit χ
        rw [trueLog] at h
        have rate : sqrt (N : ℝ) * ((50 / 193) *
            (log (mark : ℝ) + (log (modulus conductor : ℝ) + ∑ p ∈ selected, log (p : ℝ)))) =
            scale * (markLog + log (modulus conductor : ℝ)) := by
          dsimp only [scale, markLog]
          ring
        rw [rate] at h
        by_cases principal : χ = 1
        · simpa only [if_pos principal] using h
        · simpa only [if_neg principal] using h
      have nonnegative := tailHeadExpansionCoefficient_nonneg head conductor conductorSub headLarge
      change 0 ≤ ordinaryHighHeadExpansionCoefficient (ordinaryHighActiveHead N) conductor at nonnegative
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul, norm_pow]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonnegative, norm_neg, norm_one, one_pow, mul_one]
      have estimate : ‖∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
          (sprintChordMarkedCharacterColumn N mark (modulus (conductor ∪ selected)) bases χ -
            (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ))‖ ≤
          ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)), scale * (markLog + log (modulus conductor : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => every χ)
      calc
        _ ≤ ordinaryHighHeadExpansionCoefficient head conductor *
            ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)), scale * (markLog + log (modulus conductor : ℝ)) :=
          mul_le_mul_of_nonneg_left estimate nonnegative
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ordinaryHighHeadExpansion_mass head conductor selected conductorSeparate unionValid]
    _ = tailMass * scale * (volume * (head.powerset.card : ℝ) * markLog +
          volume * ∑ conductor ∈ head.powerset, log (modulus conductor : ℝ)) := by
      calc
        _ = (∑ conductor ∈ head.powerset, (volume * tailMass * scale) * markLog) +
            ∑ conductor ∈ head.powerset, (volume * tailMass * scale) * log (modulus conductor : ℝ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
    _ ≤ _ := by
      have combine := add_le_add (mul_le_mul_of_nonneg_right headMoments.2.1 selectedLogNonneg) headMoments.2.2
      exact (mul_le_mul_of_nonneg_left combine (mul_nonneg tailNonneg scaleNonneg)).trans_eq (by unfold scale markLog; ring)

#print axioms sprintCentralCenteredPhysicalTerm_error_GRH

end

end UnifiedSievePilot
