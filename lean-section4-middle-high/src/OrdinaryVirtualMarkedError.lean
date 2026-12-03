import OrdinaryVirtualCRTProjection
import OrdinaryMarkedCharacterColumn

namespace UnifiedSievePilot

open ChenSections Finset Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped BigOperators Classical

noncomputable section

def ordinaryVirtualMarkedProjectedColumn (N mark : ℕ) (eligible active : Finset ℕ)
    (coeff : Finset ℕ → ℝ) : ℂ :=
  ∑ conductor ∈ active.powerset, (upperCoefficient coeff eligible conductor : ℂ) *
    ∑ χ ∈ primitiveFamily (modulus conductor),
      ordinaryMarkedPrunedCharacterColumn N mark (modulus conductor) χ

def ordinaryVirtualMarkedProjectedCenter (N mark : ℕ) (eligible active : Finset ℕ)
    (coeff : Finset ℕ → ℝ) : ℂ :=
  ∑ conductor ∈ active.powerset, (upperCoefficient coeff eligible conductor : ℂ) *
    ∑ χ ∈ primitiveFamily (modulus conductor),
      (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ)

theorem ordinaryVirtualMarkedProjectedCenter_eq (N mark : ℕ) (eligible active : Finset ℕ)
    (prime : ∀ p ∈ active, p.Prime) (coeff : Finset ℕ → ℝ) :
    ordinaryVirtualMarkedProjectedCenter N mark eligible active coeff =
      (upperCoefficient coeff eligible ∅ : ℂ) * ((N : ℂ) / 6 / (mark.totient : ℂ)) := by
  classical
  unfold ordinaryVirtualMarkedProjectedCenter
  rw [Finset.sum_eq_single ∅]
  · have levelOne : modulus (∅ : Finset ℕ) = 1 := by simp [modulus]
    have levelPositive : 0 < modulus (∅ : Finset ℕ) := by simp [levelOne]
    let _ : NeZero (modulus (∅ : Finset ℕ)) := ⟨levelPositive.ne'⟩
    have principal : (1 : DirichletCharacter ℂ (modulus ∅)) ∈ primitiveFamily (modulus ∅) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
      exact levelOne.symm
    congr 1
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ (modulus ∅))]
    · simp
    · intro χ _ different
      simp [different]
    · exact fun no => (no principal).elim
  · intro conductor member nonempty
    have modulusPositive : 0 < modulus conductor :=
      Finset.prod_pos (fun p inConductor => (prime p (Finset.mem_powerset.mp member inConductor)).pos)
    let _ : NeZero (modulus conductor) := ⟨modulusPositive.ne'⟩
    have modNotOne : modulus conductor ≠ 1 := by
      obtain ⟨p, inside⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
      have pPrime := prime p (Finset.mem_powerset.mp member inside)
      intro one
      have factor : p ∣ modulus conductor := Finset.dvd_prod_of_mem id inside
      exact pPrime.not_dvd_one (one ▸ factor)
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro χ χMember
    have χPrimitive : χ.IsPrimitive := (Finset.mem_filter.mp χMember).2
    have nonprincipal : χ ≠ 1 := by
      intro same
      apply modNotOne
      rw [DirichletCharacter.isPrimitive_def, same, DirichletCharacter.conductor_one] at χPrimitive
      exact χPrimitive.symm
    simp [nonprincipal]
  · simp

private theorem ordinaryNestedCharacterError {ι : Type*} {characters : ι → Type*}
    (support : Finset ι) (indices : ∀ i, Finset (characters i))
    (coeff error : ι → ℝ) (column center : ∀ i, characters i → ℂ)
    (bound : ∀ i ∈ support, ∀ χ ∈ indices i, ‖column i χ - center i χ‖ ≤ error i) :
    ‖(∑ i ∈ support, (coeff i : ℂ) * ∑ χ ∈ indices i, column i χ) -
      (∑ i ∈ support, (coeff i : ℂ) * ∑ χ ∈ indices i, center i χ)‖ ≤
      ∑ i ∈ support, |coeff i| * ((indices i).card : ℝ) * error i := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i member => ?_)
  rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib, Complex.norm_real, Real.norm_eq_abs]
  have inner := (norm_sum_le (indices i) (fun χ => column i χ - center i χ)).trans
    (Finset.sum_le_sum (bound i member))
  exact (mul_le_mul_of_nonneg_left inner (abs_nonneg _)).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring)

set_option maxHeartbeats 3000000 in
/-- The actual active-character error is dominated by the two moments of
the full coefficient table. Omitting conductors can only decrease the bound. -/
theorem ordinaryVirtualMarkedProjectedColumn_error_GRH [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (markPositive : 0 < mark)
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (markLog : 3 ≤ log (mark : ℝ)) (eligible active : Finset ℕ)
    (subset : active ⊆ eligible) (prime : ∀ p ∈ active, p.Prime)
    (numbersUnit : ∀ p ∈ active, N.Coprime p) (markUnit : N.Coprime mark)
    (marksUnit : ∀ p ∈ active, mark.Coprime p)
    (level : ∀ conductor ⊆ active, log ((mark * modulus conductor : ℕ) : ℝ) ≤ 120)
    (coeff : Finset ℕ → ℝ) :
    ‖ordinaryVirtualMarkedProjectedColumn N mark eligible active coeff -
        ordinaryVirtualMarkedProjectedCenter N mark eligible active coeff‖ ≤
      sqrt (N : ℝ) * (50 / 193 : ℝ) *
        (log (mark : ℝ) * ordinaryCRTFourierMoment eligible coeff (fun _ => 1) +
          ordinaryCRTFourierMoment eligible coeff (fun m => log (m : ℝ))) := by
  let scale := sqrt (N : ℝ) * (50 / 193 : ℝ)
  let _ : NeZero mark := ⟨markPositive.ne'⟩
  have spectrumNonnegative (conductor : Finset ℕ) :
      0 ≤ |upperCoefficient coeff eligible conductor| * ((primitiveFamily (modulus conductor)).card : ℝ) *
        (log (mark : ℝ) + log (modulus conductor : ℝ)) := by
    have leftLog : 0 ≤ log (mark : ℝ) := log_natCast_nonneg _
    have rightLog : 0 ≤ log (modulus conductor : ℝ) := log_natCast_nonneg _
    positivity
  have characterBound (conductor : Finset ℕ) (member : conductor ∈ active.powerset)
      (χ : DirichletCharacter ℂ (modulus conductor)) :
      ‖ordinaryMarkedPrunedCharacterColumn N mark (modulus conductor) χ -
        (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ)‖ ≤
        scale * (log (mark : ℝ) + log (modulus conductor : ℝ)) := by
    have support := Finset.mem_powerset.mp member
    have modulusPositive : 0 < modulus conductor := prod_pos fun p present => (prime p (support present)).pos
    let _ : NeZero (modulus conductor) := ⟨modulusPositive.ne'⟩
    have markCoprime : mark.Coprime (modulus conductor) :=
      Nat.coprime_prod_right_iff.mpr fun p present => marksUnit p (support present)
    have numberCoprime : N.Coprime (modulus conductor) :=
      Nat.coprime_prod_right_iff.mpr fun p present => numbersUnit p (support present)
    have h := ordinaryMarkedPrunedCharacterColumn_error_GRH left right (level conductor support) markLog
      markCoprime markUnit numberCoprime χ
    unfold scale
    by_cases principal : χ = 1
    · simp only [if_pos principal] at h ⊢
      convert h using 1 <;> ring
    · simp only [if_neg principal] at h ⊢
      convert h using 1 <;> ring
  calc
    _ ≤ ∑ conductor ∈ active.powerset, |upperCoefficient coeff eligible conductor| *
        ((primitiveFamily (modulus conductor)).card : ℝ) *
        (scale * (log (mark : ℝ) + log (modulus conductor : ℝ))) :=
      ordinaryNestedCharacterError active.powerset (fun c => primitiveFamily (modulus c))
        (upperCoefficient coeff eligible) (fun c => scale * (log (mark : ℝ) + log (modulus c : ℝ)))
        (fun c => ordinaryMarkedPrunedCharacterColumn N mark (modulus c))
        (fun _ χ => (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ))
        (fun c member χ _ => characterBound c member χ)
    _ = ∑ conductor ∈ active.powerset,
        scale * (|upperCoefficient coeff eligible conductor| *
          ((primitiveFamily (modulus conductor)).card : ℝ) *
          (log (mark : ℝ) + log (modulus conductor : ℝ))) := by
      exact Finset.sum_congr rfl (fun c _ => by ring)
    _ ≤ ∑ conductor ∈ eligible.powerset,
        scale * (|upperCoefficient coeff eligible conductor| *
          ((primitiveFamily (modulus conductor)).card : ℝ) *
          (log (mark : ℝ) + log (modulus conductor : ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr subset)
        (fun conductor _ _ => mul_nonneg (by dsimp [scale]; positivity) (spectrumNonnegative conductor))
    _ = _ := by
      rw [← Finset.mul_sum]
      change scale * _ = scale * _
      apply congrArg (fun value : ℝ => scale * value)
      unfold ordinaryCRTFourierMoment
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro conductor _
      ring

#print axioms ordinaryVirtualMarkedProjectedCenter_eq
#print axioms ordinaryVirtualMarkedProjectedColumn_error_GRH

end
end UnifiedSievePilot
