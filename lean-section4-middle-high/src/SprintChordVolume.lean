import SprintChordVirtual
import OrdinaryVirtualSquareVolume

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators Classical

noncomputable section

private theorem sprintChordVolumeFactor_eq {p : ℕ} (above : 2 < p) :
    1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  have primeBound : (2 : ℝ) < p := by exact_mod_cast above
  have notZero : (p : ℝ) - 1 ≠ 0 := by linarith only [primeBound]
  field_simp
  ring

private theorem sprintChordVolumeFactor_bounds {p : ℕ} (above : 2 < p) :
    0 < 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have primeBound : (2 : ℝ) < p := by exact_mod_cast above
  have positive : 0 < (p : ℝ) - 1 := by linarith only [primeBound]
  exact ⟨sub_pos.mpr ((div_lt_one positive).mpr (by linarith)), sub_le_self _ (by positivity)⟩

private theorem sprintChordPhysicalVolume_with_missing {N : ℕ} (positive : 0 < N)
    (missing : Finset ℕ)
    (valid : ∀ p ∈ missing, p.Prime ∧ 2 < p ∧ p ∣ N ∧
      (p : ℝ) ≤ exp ((3 / 32) * log (N : ℝ))) :
    ((N : ℝ) / 6) * ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) ≤
      sieveScale N * ordinarySquareNoHitProbability missing := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  let full := (range (⌈cutoff⌉₊ + 1)).filter (fun p : ℕ => 2 < p ∧ p.Prime ∧ (p : ℝ) < cutoff)
  let factor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
  have included (p : ℕ) (prime : p.Prime) (above : 2 < p) (below : (p : ℝ) ≤ cutoff) : p ∈ full := by
    have before := lt_of_le_of_ne below (Ne.symm (ordinaryPrimeCutoff_ne_prime positive prime))
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_ceil.mpr before).trans (Nat.lt_succ_self _)),
      above, prime, before⟩
  have subset : sievePrimes N ∪ missing ⊆ full := by
    intro p member
    rcases mem_union.mp member with active | deleted
    · obtain ⟨below, prime, above, _⟩ := mem_filter.mp active
      exact included p prime above ((Nat.le_floor_iff (exp_pos _).le).mp
        (Nat.le_of_lt_succ (mem_range.mp below)))
    · obtain ⟨prime, above, _, below⟩ := valid p deleted
      exact included p prime above below
  have disjoint : Disjoint (sievePrimes N) missing := by
    rw [Finset.disjoint_left]
    intro p active deleted
    exact (mem_filter.mp active).2.2.2 (valid p deleted).2.2.1
  have comparison : ∏ p ∈ full, factor p ≤ ∏ p ∈ sievePrimes N ∪ missing, factor p :=
    Finset.prod_le_prod_of_subset_of_le_one₀ subset
      (fun p member => (sprintChordVolumeFactor_bounds (mem_filter.mp member).2.1).1.le)
      (fun p member _ => (sprintChordVolumeFactor_bounds (mem_filter.mp member).2.1).2)
  rw [prod_union disjoint] at comparison
  have missingProduct : (∏ p ∈ missing, factor p) = ordinarySquareNoHitProbability missing := by
    apply prod_congr rfl
    intro p member
    exact sprintChordVolumeFactor_eq (valid p member).2.1
  rw [missingProduct] at comparison
  have fullEq : ordinaryPrimeVolumeBefore cutoff = ∏ p ∈ full, factor p := by
    unfold ordinaryPrimeVolumeBefore
    apply prod_congr
    · ext p
      simp only [full, mem_filter]
    · intro p _
      rfl
  rw [fullEq, sieveScale, mul_assoc]
  exact mul_le_mul_of_nonneg_left comparison (by positivity : 0 ≤ (N : ℝ) / 6)

private theorem sprintChordOmittedPrimes_condition {N p : ℕ}
    (member : p ∈ sprintChordOmittedSquarePrimes N) :
    p.Prime ∧ 2 < p ∧ p ∣ N ∧ (p : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ)) := by
  obtain ⟨factor, above, below⟩ := Finset.mem_filter.mp member
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
  exact ⟨prime, (by decide : 2 < 5).trans above, divides, below⟩

/-- Normalizing the full virtually projected square yields the paper's
full-prime volume and 3/8 exact head, for any admissible integer. -/
theorem sprintChordVirtualPrincipalNormalization {N : ℕ} (positive : 0 < N)
    (headValid : (5 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ))) :
    ((N : ℝ) / 6) * ordinaryHighActiveHeadVolume N /
      ordinarySquareNoHitProbability (sprintChordOmittedSquarePrimes N) ≤
    ((3 / 8 : ℝ) / ordinaryPrimeVolumeBefore (exp ((3 / 32 : ℝ) * log (N : ℝ)))) * sieveScale N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  let omitted := sprintChordOmittedSquarePrimes N
  let head : Finset ℕ := {3, 5}
  let missingHead := head.filter (fun p => p ∣ N)
  let factor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
  have headCondition (p : ℕ) (member : p ∈ head) : p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ cutoff := by
    simp only [head, mem_insert, mem_singleton] at member
    rcases member with rfl | rfl
    · exact ⟨by decide, by decide, (by norm_num : (3 : ℝ) ≤ 5).trans headValid⟩
    · exact ⟨by decide, by decide, headValid⟩
  have disjoint : Disjoint omitted missingHead := by
    rw [Finset.disjoint_left]
    intro p first second
    have above := (mem_filter.mp first).2.1
    have member := (mem_filter.mp second).1
    simp only [head, mem_insert, mem_singleton] at member
    omega
  have comparison := sprintChordPhysicalVolume_with_missing positive (omitted ∪ missingHead) (by
    intro p member
    rcases mem_union.mp member with omittedMember | headMember
    · exact sprintChordOmittedPrimes_condition omittedMember
    · obtain ⟨pHead, divides⟩ := mem_filter.mp headMember
      obtain ⟨prime, above, below⟩ := headCondition p pHead
      exact ⟨prime, above, divides, below⟩)
  unfold ordinarySquareNoHitProbability at comparison
  rw [prod_union disjoint] at comparison
  change ((N : ℝ) / 6) * ordinaryPrimeVolumeBefore cutoff ≤
    sieveScale N * (ordinarySquareNoHitProbability omitted * ordinarySquareNoHitProbability missingHead) at comparison
  have headFull : ordinaryHighActiveHeadVolume N * ordinarySquareNoHitProbability missingHead = (3 / 8 : ℝ) := by
    have equal : ordinarySquareNoHitProbability missingHead = ∏ p ∈ missingHead, factor p := by
      apply prod_congr rfl
      intro p member
      exact (sprintChordVolumeFactor_eq (headCondition p (mem_filter.mp member).1).2.1).symm
    rw [equal]
    change (∏ p ∈ head.filter (fun p => ¬p ∣ N), factor p) *
      (∏ p ∈ head.filter (fun p => p ∣ N), factor p) = _
    rw [mul_comm, prod_filter_mul_prod_filter_not]
    norm_num [head, factor, prod_insert]
  have headNonnegative : 0 ≤ ordinaryHighActiveHeadVolume N := by
    apply prod_nonneg
    intro p member
    exact (sprintChordVolumeFactor_bounds (headCondition p (mem_filter.mp member).1).2.1).1.le
  have omittedPositive := ordinarySquareNoHitProbability_pos
    (fun p (member : p ∈ omitted) => (sprintChordOmittedPrimes_condition member).2.1)
  have volumePositive := ordinaryPrimeVolumeBefore_pos cutoff
  apply (div_le_iff₀ omittedPositive).mpr
  apply le_of_mul_le_mul_right _ volumePositive
  calc
    _ = ordinaryHighActiveHeadVolume N * (((N : ℝ) / 6) * ordinaryPrimeVolumeBefore cutoff) := by ring
    _ ≤ ordinaryHighActiveHeadVolume N *
        (sieveScale N * (ordinarySquareNoHitProbability omitted * ordinarySquareNoHitProbability missingHead)) :=
      mul_le_mul_of_nonneg_left comparison headNonnegative
    _ = _ := by
      rw [show ordinaryHighActiveHeadVolume N *
          (sieveScale N * (ordinarySquareNoHitProbability omitted * ordinarySquareNoHitProbability missingHead)) =
          (ordinaryHighActiveHeadVolume N * ordinarySquareNoHitProbability missingHead) *
            (sieveScale N * ordinarySquareNoHitProbability omitted) by ring, headFull]
      change _ = (((3 / 8 : ℝ) / ordinaryPrimeVolumeBefore cutoff * sieveScale N) *
        ordinarySquareNoHitProbability omitted) * ordinaryPrimeVolumeBefore cutoff
      field_simp [volumePositive.ne']

#print axioms sprintChordVirtualPrincipalNormalization

end
end UnifiedSievePilot
