import OrdinaryVirtualSquare
import OrdinaryHighVolume

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinaryHighActiveHeadVolume (N : ℕ) : ℝ :=
  ∏ p ∈ ({3, 5} : Finset ℕ).filter (fun p => ¬p ∣ N), (1 - 1 / ((p : ℝ) - 1))

private theorem ordinaryHighVolumeFactor_eq {p : ℕ} (above : 2 < p) :
    1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  have primeBound : (2 : ℝ) < p := by exact_mod_cast above
  have notZero : (p : ℝ) - 1 ≠ 0 := by linarith only [primeBound]
  field_simp
  ring

private theorem ordinaryHighVolumeFactor_bounds {p : ℕ} (above : 2 < p) :
    0 < 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have primeBound : (2 : ℝ) < p := by exact_mod_cast above
  have positive : 0 < (p : ℝ) - 1 := by linarith only [primeBound]
  exact ⟨sub_pos.mpr ((div_lt_one positive).mpr (by linarith)), sub_le_self _ (by positivity)⟩

private theorem ordinaryHighPhysicalVolume_with_missing {N : ℕ} (positive : 0 < N)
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
      (fun p member => (ordinaryHighVolumeFactor_bounds (mem_filter.mp member).2.1).1.le)
      (fun p member _ => (ordinaryHighVolumeFactor_bounds (mem_filter.mp member).2.1).2)
  rw [prod_union disjoint] at comparison
  have missingProduct : (∏ p ∈ missing, factor p) = ordinarySquareNoHitProbability missing := by
    apply prod_congr rfl
    intro p member
    exact ordinaryHighVolumeFactor_eq (valid p member).2.1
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

private theorem ordinaryHighOmittedPrimes_condition {N mark p : ℕ}
    (member : p ∈ ordinaryHighSquareOmittedPrimes N mark) :
    p.Prime ∧ 2 < p ∧ p ∣ N ∧ (p : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
  obtain ⟨support, divides⟩ := mem_filter.mp member
  obtain ⟨_, prime, above, below⟩ := mem_filter.mp support
  exact ⟨prime, (by decide : 2 < 5).trans above, divides, below⟩

/-- The real sieve scale absorbs the virtual no-hit denominator at the
exact full-prime volume used by the high-band error ledger. -/
theorem ordinaryPilotHighVirtualVolume {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    ((N : ℝ) / 6) * (ordinaryHighVolume
      (ordinaryPilotRootCap (exp ((3 / 32) * log (N : ℝ)))) : ℝ) ≤
      sieveScale N * ordinarySquareNoHitProbability (ordinaryHighSquareOmittedPrimes N mark) := by
  rw [ordinaryPilotHighVolume_exact left right]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact ordinaryHighPhysicalVolume_with_missing positive _ (fun _ => ordinaryHighOmittedPrimes_condition)

/-- The omitted 3/5 factors cancel against the active head principal
factor, leaving the full head factor `3/8` used in every high-band price. -/
theorem ordinaryPilotHighVirtualPrincipalNormalization {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    ((N : ℝ) / 6) * ordinaryHighActiveHeadVolume N /
      ordinarySquareNoHitProbability (ordinaryHighSquareOmittedPrimes N mark) ≤
    ((3 / 8 : ℝ) / (ordinaryHighVolume
      (ordinaryPilotRootCap (exp ((3 / 32) * log (N : ℝ)))) : ℝ)) * sieveScale N := by
  rw [ordinaryPilotHighVolume_exact left right]
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  let omitted := ordinaryHighSquareOmittedPrimes N mark
  let head : Finset ℕ := {3, 5}
  let missingHead := head.filter (fun p => p ∣ N)
  let factor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have cutoffLower : 77 ≤ cutoff := (ordinaryPilot_primeCutoff left right).1
  have headCondition (p : ℕ) (member : p ∈ head) : p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ cutoff := by
    simp only [head, mem_insert, mem_singleton] at member
    rcases member with rfl | rfl
    · exact ⟨by decide, by decide, (by norm_num : (3 : ℝ) ≤ 77).trans cutoffLower⟩
    · exact ⟨by decide, by decide, (by norm_num : (5 : ℝ) ≤ 77).trans cutoffLower⟩
  have disjoint : Disjoint omitted missingHead := by
    rw [Finset.disjoint_left]
    intro p first second
    have above := (mem_filter.mp (mem_filter.mp first).1).2.2.1
    have member := (mem_filter.mp second).1
    simp only [head, mem_insert, mem_singleton] at member
    omega
  have comparison := ordinaryHighPhysicalVolume_with_missing positive (omitted ∪ missingHead) (by
    intro p member
    rcases mem_union.mp member with omittedMember | headMember
    · exact ordinaryHighOmittedPrimes_condition omittedMember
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
      exact (ordinaryHighVolumeFactor_eq (headCondition p (mem_filter.mp member).1).2.1).symm
    rw [equal]
    change (∏ p ∈ head.filter (fun p => ¬p ∣ N), factor p) *
      (∏ p ∈ head.filter (fun p => p ∣ N), factor p) = _
    rw [mul_comm, prod_filter_mul_prod_filter_not]
    norm_num [head, factor, prod_insert]
  have headNonnegative : 0 ≤ ordinaryHighActiveHeadVolume N := by
    apply prod_nonneg
    intro p member
    exact (ordinaryHighVolumeFactor_bounds (headCondition p (mem_filter.mp member).1).2.1).1.le
  have omittedPositive := ordinarySquareNoHitProbability_pos
    (fun p (member : p ∈ omitted) => (ordinaryHighOmittedPrimes_condition member).2.1)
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

/-- The rational multiplier from the high-band ledger bounds the genuine
square-root error after the virtual average is deconditioned. -/
theorem ordinaryPilotHighVirtualErrorNormalization {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    sqrt (N : ℝ) / ordinarySquareNoHitProbability (ordinaryHighSquareOmittedPrimes N mark) ≤
      (ordinaryHighErrorNormalization
        (ordinaryPilotRootCap (exp ((3 / 32) * log (N : ℝ)))) : ℝ) * sieveScale N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  let cap := ordinaryPilotRootCap cutoff
  let omitted := ordinaryHighSquareOmittedPrimes N mark
  let volume : ℝ := ordinaryHighVolume cap
  let normalization : ℝ := ordinaryHighErrorNormalization cap
  have naturalPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have nPositive : (0 : ℝ) < N := Nat.cast_pos.mpr naturalPositive
  have volumePositive : 0 < volume := by
    unfold volume cap cutoff
    rw [ordinaryPilotHighVolume_exact left right]
    exact ordinaryPrimeVolumeBefore_pos _
  have volumeRatPositive : 0 < ordinaryHighVolume cap := by
    have castPositive : (0 : ℝ) < (ordinaryHighVolume cap : ℝ) := volumePositive
    exact_mod_cast castPositive
  have omittedPositive := ordinarySquareNoHitProbability_pos
    (fun p (member : p ∈ omitted) => (ordinaryHighOmittedPrimes_condition member).2.1)
  have certificate := ordinaryHighErrorNormalization_sound left volumeRatPositive
  have prefactorPositive : 0 < 6 * exp (-log (N : ℝ) / 2) / volume :=
    div_pos (mul_pos (by norm_num) (exp_pos _)) volumePositive
  have sqrtEq : sqrt (N : ℝ) = exp (-log (N : ℝ) / 2) * N := by
    calc
      sqrt (N : ℝ) = exp (log (N : ℝ) / 2) := by
        rw [← log_sqrt nPositive.le, exp_log (sqrt_pos.mpr nPositive)]
      _ = exp (-log (N : ℝ) / 2 + log (N : ℝ)) := by congr 1; ring
      _ = _ := by rw [exp_add, exp_log nPositive]
  apply (div_le_iff₀ omittedPositive).mpr
  calc
    sqrt (N : ℝ) = (6 * exp (-log (N : ℝ) / 2) / volume) * ((N : ℝ) / 6 * volume) := by
      rw [sqrtEq]
      field_simp [volumePositive.ne'] <;> ring
    _ ≤ normalization * ((N : ℝ) / 6 * volume) :=
      mul_le_mul_of_nonneg_right certificate (mul_nonneg (by positivity) volumePositive.le)
    _ ≤ (normalization * sieveScale N) * ordinarySquareNoHitProbability omitted := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ordinaryPilotHighVirtualVolume (mark := mark) left right)
        (prefactorPositive.le.trans certificate)

#print axioms ordinaryPilotHighVirtualVolume
#print axioms ordinaryPilotHighVirtualPrincipalNormalization
#print axioms ordinaryPilotHighVirtualErrorNormalization

end
end UnifiedSievePilot
