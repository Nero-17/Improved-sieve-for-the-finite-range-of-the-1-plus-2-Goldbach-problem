import SprintLowSwitchedStructure

namespace UnifiedSievePilot

open Finset Real

noncomputable section

/-- The original full Euler product over odd primes up to the moving cutoff. -/
def sprintTailSwitchedAllOddVolume (N : ℕ) : ℝ :=
  ∏ p ∈ (range (⌊exp ((3 / 32 : ℝ) * log (N : ℝ))⌋₊ + 1)).filter
      (fun p : ℕ => 2 < p ∧ p.Prime), switchedVirtualSurvival p

/-- The all-active virtual tail omits the explicit head factors 3, 5, and 7. -/
theorem sprintTailSwitched_allOddVolume_eq {N : ℕ} (cutoffLower :
    (7 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ))) :
    sprintTailSwitchedAllOddVolume N = (5 / 16) * switchedAllActiveTailVolume N := by
  let limit := ⌊exp ((3 / 32 : ℝ) * log (N : ℝ))⌋₊
  have limitLower : 7 ≤ limit := (Nat.le_floor_iff (exp_pos _).le).mpr cutoffLower
  have partition : (range (limit + 1)).filter (fun p : ℕ => 2 < p ∧ p.Prime) =
      ordinaryHeadPrimes ∪ ordinaryPrimePrefix limit := by
    ext p
    simp only [mem_filter, mem_range, mem_union, ordinaryPrimePrefix, mem_ordinaryHeadPrimes_iff]
    constructor
    · rintro ⟨inRange, odd, prime⟩
      rcases le_or_gt p 7 with small | large
      · exact Or.inl ⟨odd, small, prime⟩
      · exact Or.inr ⟨inRange, large, prime⟩
    · rintro (⟨odd, small, prime⟩ | ⟨inRange, large, prime⟩)
      · exact ⟨Nat.lt_succ_of_le (small.trans limitLower), odd, prime⟩
      · exact ⟨inRange, (by decide : 2 < 7).trans large, prime⟩
  have disjoint : Disjoint ordinaryHeadPrimes (ordinaryPrimePrefix limit) :=
    Finset.disjoint_left.mpr fun p left right =>
      (not_lt_of_ge ((mem_ordinaryHeadPrimes_iff p).mp left).2.1) (mem_filter.mp right).2.1
  have head : (∏ p ∈ ordinaryHeadPrimes, switchedVirtualSurvival p) = (5 / 16 : ℝ) := by
    norm_num [ordinaryHeadPrimes, switchedVirtualSurvival]
  change (∏ p ∈ (range (limit + 1)).filter (fun p : ℕ => 2 < p ∧ p.Prime),
    switchedVirtualSurvival p) = (5 / 16) * switchedAllActiveTailVolume N
  rw [partition, prod_union disjoint, head] <;> rfl

/-- The exterior head and virtual-prime factors cancel against the actual
Euler volume except for the genuinely omitted primes above the cutoff. -/
theorem sprintTailSwitched_virtualHead_eq {N : ℕ} (lengthLower : 280 ≤ log (N : ℝ)) :
    let radius := switchedRadius (log (N : ℝ))
    let survival := switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList
    ordinaryHeadVolume N * survival⁻¹ / sieveScale N =
      (switchedPilotTailScale N * switchedOmittedSurvival N radius)⁻¹ := by
  intro radius survival
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have geometry := sprintSwitched_geometry (show 42 ≤ log (N : ℝ) by linarith only [lengthLower])
  have normalization := sprintSwitched_normalization positive geometry.1 geometry.2
  change sieveScale N * survival =
    ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
      switchedOmittedSurvival N radius at normalization
  have reorder : sieveScale N * survival = ordinaryHeadVolume N *
      (switchedPilotTailScale N * switchedOmittedSurvival N radius) := by
    rw [normalization]
    unfold switchedPilotTailScale
    ring
  have headNonzero := (switchedPilotHeadVolume_pos N).ne'
  calc
    _ = ordinaryHeadVolume N / (sieveScale N * survival) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [reorder]
      simp only [div_eq_mul_inv, mul_inv_rev]
      rw [mul_left_comm, mul_inv_cancel₀ headNonzero, mul_one]

/-- The extra virtual normalization in the square costs at most the product
over all missing tail primes, since each local inverse factor is at least one. -/
theorem sprintTailSwitched_virtualInverse_le {N radius : ℕ} (positive : 0 < N) :
    (switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList)⁻¹ ≤
      ∏ p ∈ N.primeFactors.filter (fun p => 7 < p), (switchedVirtualSurvival p)⁻¹ := by
  let missing := switchedMissingPrimes N radius
  let allMissing := N.primeFactors.filter (fun p => 7 < p)
  have subset : missing ⊆ allMissing := by
    intro p member
    obtain ⟨eligible, divides⟩ := mem_filter.mp member
    obtain ⟨large, _, prime⟩ := switchedEligiblePrimes_spec eligible
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, divides, positive.ne'⟩, by omega⟩
  have oneLe {p : ℕ} (member : p ∈ allMissing) : 1 ≤ (switchedVirtualSurvival p)⁻¹ := by
    have large : (7 : ℝ) < p := by exact_mod_cast (mem_filter.mp member).2
    unfold switchedVirtualSurvival
    have denominator : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr ((div_lt_one denominator).2 (by linarith)))).2
    linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) denominator.le]
  change (switchedVirtualSurvivalProduct missing.toList)⁻¹ ≤ _
  unfold switchedVirtualSurvivalProduct
  have fromList : (missing.toList.map switchedVirtualSurvival).prod =
      ∏ p ∈ missing, switchedVirtualSurvival p := by simp
  rw [fromList, ← Finset.prod_inv_distrib]
  change (∏ p ∈ missing, (switchedVirtualSurvival p)⁻¹) ≤ ∏ p ∈ allMissing, (switchedVirtualSurvival p)⁻¹
  have partition : missing ∪ (allMissing \ missing) = allMissing := by
    rw [union_comm, sdiff_union_of_subset subset]
  have disjoint : Disjoint missing (allMissing \ missing) := by
    exact Finset.disjoint_left.mpr fun p inMissing inDifference => (mem_sdiff.mp inDifference).2 inMissing
  rw [← partition, prod_union disjoint]
  apply le_mul_of_one_le_right (prod_nonneg (fun p member => zero_le_one.trans (oneLe (subset member))))
  have productAtLeastOne (primes : Finset ℕ)
      (bounds : ∀ p ∈ primes, 1 ≤ (switchedVirtualSurvival p)⁻¹) :
      1 ≤ ∏ p ∈ primes, (switchedVirtualSurvival p)⁻¹ := by
    classical
    induction primes using Finset.induction_on with
    | empty => simp
    | @insert p rest outside ih =>
      rw [prod_insert outside]
      have current := bounds p (mem_insert_self _ _)
      have remaining := ih (fun q inRest => bounds q (mem_insert_of_mem inRest))
      simpa only [one_mul] using mul_le_mul current remaining (by norm_num : (0 : ℝ) ≤ 1)
        (zero_le_one.trans current)
  exact productAtLeastOne _ (fun p member => oneLe (mem_sdiff.mp member).1)

theorem sprintTailSwitched_virtualInverse_le_originalFactor {N radius : ℕ} (positive : 0 < N) :
    (switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList)⁻¹ ≤
      ∏ p ∈ N.primeFactors.filter (fun p => 7 < p), (1 + 1 / ((p : ℝ) - 2)) := by
  refine (sprintTailSwitched_virtualInverse_le positive).trans_eq ?_
  apply prod_congr rfl
  intro p member
  have large : (7 : ℝ) < p := by exact_mod_cast (mem_filter.mp member).2
  have minusOne : 0 < (p : ℝ) - 1 := by linarith only [large]
  have minusTwo : 0 < (p : ℝ) - 2 := by linarith only [large]
  have survival : switchedVirtualSurvival p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    unfold switchedVirtualSurvival
    field_simp [minusOne.ne'] <;> ring
  rw [survival, inv_div]
  field_simp [minusTwo.ne'] <;> ring

/-- Exterior normalization for the two inverse Selberg denominators. -/
theorem sprintTailSwitched_virtualHead_square_le {N : ℕ} (lengthLower : 280 ≤ log (N : ℝ)) :
    let radius := switchedRadius (log (N : ℝ))
    let survival := switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList
    ordinaryHeadVolume N * survival⁻¹ ^ 2 / sieveScale N ≤
      (switchedPilotTailScale N * switchedOmittedSurvival N radius)⁻¹ *
        ∏ p ∈ N.primeFactors.filter (fun p => 7 < p), (1 + 1 / ((p : ℝ) - 2)) := by
  intro radius survival
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have survivalNonnegative : 0 ≤ survival := (switchedVirtualSurvivalProduct_pos _ (fun p inList => by
    have eligible := (mem_filter.mp (Finset.mem_toList.mp inList)).1
    exact (show 2 < 11 by decide).trans_le (switchedEligiblePrimes_spec eligible).1)).le
  have headNonnegative : 0 ≤ ordinaryHeadVolume N * survival⁻¹ / sieveScale N :=
    div_nonneg (mul_nonneg (switchedPilotHeadVolume_pos N).le (inv_nonneg.mpr survivalNonnegative))
      (sieveScale_pos positive).le
  have missing := sprintTailSwitched_virtualInverse_le_originalFactor (radius := ⌊radius⌋₊) positive
  have exactExterior := sprintTailSwitched_virtualHead_eq lengthLower
  change ordinaryHeadVolume N * survival⁻¹ / sieveScale N =
    (switchedPilotTailScale N * switchedOmittedSurvival N radius)⁻¹ at exactExterior
  calc
    _ = (ordinaryHeadVolume N * survival⁻¹ / sieveScale N) * survival⁻¹ := by ring
    _ ≤ _ := by
      rw [← exactExterior]
      exact mul_le_mul_of_nonneg_left missing headNonnegative

#print axioms sprintTailSwitched_allOddVolume_eq
#print axioms sprintTailSwitched_virtualHead_eq
#print axioms sprintTailSwitched_virtualInverse_le
#print axioms sprintTailSwitched_virtualInverse_le_originalFactor
#print axioms sprintTailSwitched_virtualHead_square_le

end

end UnifiedSievePilot
