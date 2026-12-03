import SprintTailTerminalBlockPrice
import SprintTailTerminalPruning

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

private theorem terminal_childDensity {p : ℕ} (large : 3 ≤ p) :
    0 ≤ ordinaryPrimeDensity p ∧ ordinaryPrimeDensity p ≤ 1 - ordinaryPrimeDensity p := by
  have lower : (3 : ℝ) ≤ p := by exact_mod_cast large
  have positive : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by linarith only [lower])
  have half : ordinaryPrimeDensity p ≤ (1 / 2 : ℝ) := by
    unfold ordinaryPrimeDensity
    exact (div_le_iff₀ positive).mpr (by linarith only [lower])
  exact ⟨div_nonneg zero_le_one positive.le, by linarith only [half]⟩

theorem sprintTailTerminal_childMass_mono {smaller larger : Finset ℕ} (contained : smaller ⊆ larger)
    (large : ∀ p ∈ larger, 3 ≤ p) :
    sprintTailTerminalChildMass smaller ≤ sprintTailTerminalChildMass larger := by
  let extra := larger \ smaller
  have densitySplit : (∑ p ∈ extra, ordinaryPrimeDensity p) + ∑ p ∈ smaller, ordinaryPrimeDensity p =
      ∑ p ∈ larger, ordinaryPrimeDensity p := sum_sdiff contained
  have survivalSplit : (∑ p ∈ extra, (1 - ordinaryPrimeDensity p)) + ∑ p ∈ smaller, (1 - ordinaryPrimeDensity p) =
      ∑ p ∈ larger, (1 - ordinaryPrimeDensity p) := sum_sdiff contained
  have density (p : ℕ) (member : p ∈ extra) := terminal_childDensity (large p (mem_sdiff.mp member).1)
  have densityNN : 0 ≤ ∑ p ∈ extra, ordinaryPrimeDensity p := sum_nonneg fun p hp => (density p hp).1
  have loss : (∑ p ∈ extra, ordinaryPrimeDensity p) ≤ ∑ p ∈ extra, (1 - ordinaryPrimeDensity p) :=
    sum_le_sum fun p hp => (density p hp).2
  have constantSplit : sprintTailTerminalChildConstant smaller =
      sprintTailTerminalChildConstant larger + ∑ p ∈ extra, ordinaryPrimeDensity p := by
    unfold sprintTailTerminalChildConstant
    linarith only [densitySplit]
  have triangle := abs_add_le (sprintTailTerminalChildConstant larger) (∑ p ∈ extra, ordinaryPrimeDensity p)
  rw [abs_of_nonneg densityNN, ← constantSplit] at triangle
  unfold sprintTailTerminalChildMass
  linarith only [triangle, loss, survivalSplit]

private theorem terminal_fixed_nonunit {N : ℕ} (bases fixed children : Finset ℕ)
    (nonunit : ¬N.Coprime (modulus fixed)) : sprintTailTerminalAPError N bases fixed children = 0 := by
  unfold sprintTailTerminalAPError
  rw [ordinaryHeadAPError_zero_of_not_coprime nonunit]
  have childrenZero : (∑ p ∈ children, ordinaryHeadAPError N (modulus (insert p fixed)) bases) = 0 := by
    apply sum_eq_zero
    intro p _
    apply ordinaryHeadAPError_zero_of_not_coprime
    intro coprime
    exact nonunit (coprime.coprime_dvd_right (prod_dvd_prod_of_subset _ _ _ (subset_insert _ _)))
  rw [childrenZero, sub_zero]

set_option maxHeartbeats 1400000 in
/-- GRH control on the signed physical block with any original pruning bases.
The auxiliary common pruning is charged separately, including every optional
child that could contribute. -/
theorem sprintTailTerminal_AP_le_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (even : Even N) (bases extra fixed children : Finset ℕ)
    (primeAuxiliary : ∀ p ∈ bases ∪ extra, p.Prime) (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 7 < p)
    (supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases ∪ extra)
    {logBound : ℝ} (level : log (modulus (ordinaryActiveHead N ∪ fixed) : ℝ) ≤ logBound)
    (childLevel : ∀ p ∈ children, log (modulus (ordinaryActiveHead N ∪ insert p fixed) : ℝ) ≤ logBound)
    (levelLarge : logBound ≤ (3 / 5) * log (N : ℝ)) :
    |sprintTailTerminalAPError N bases fixed children| ≤
      (5 / 2 : ℝ) * sprintTailTerminalCharacterPrice N (bases ∪ extra) logBound * sprintTailTerminalChildMass children +
      ((children.card : ℝ) + 1) * ((extra.card : ℝ) * (log (N : ℝ) / 4)) := by
  let childrenActive := children.filter (fun p => ¬p ∣ N)
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lengthLower]
  have logNN : 0 ≤ logBound := (log_natCast_nonneg _).trans level
  have priceNN : 0 ≤ sprintTailTerminalCharacterPrice N (bases ∪ extra) logBound := by
    unfold sprintTailTerminalCharacterPrice
    positivity
  have childrenLarge (p : ℕ) (hp : p ∈ children) : 3 ≤ p := by
    have large := (valid p (mem_union_right _ hp)).2
    omega
  have childMassNN : 0 ≤ sprintTailTerminalChildMass children := by
    unfold sprintTailTerminalChildMass
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun p hp =>
      ((terminal_childDensity (childrenLarge p hp)).1.trans (terminal_childDensity (childrenLarge p hp)).2))
  by_cases fixedUnit : N.Coprime (modulus fixed)
  · have activeBound : childrenActive ⊆ children := filter_subset _ _
    have allActive (p : ℕ) (hp : p ∈ fixed ∪ childrenActive) : p.Prime ∧ 7 < p ∧ ¬p ∣ N := by
      rcases mem_union.mp hp with inFixed | inChild
      · have facts := valid p (mem_union_left _ inFixed)
        have cp := Nat.coprime_prod_right_iff.mp fixedUnit p inFixed
        exact ⟨facts.1, facts.2, facts.1.coprime_iff_not_dvd.mp cp.symm⟩
      · have facts := valid p (mem_union_right _ (activeBound inChild))
        exact ⟨facts.1, facts.2, (mem_filter.mp inChild).2⟩
    have headSeparate {w : Finset ℕ} (contains : w ⊆ fixed ∪ children) :
        (modulus w).Coprime (∏ p ∈ ordinaryHeadPrimes, p) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have facts := (mem_ordinaryHeadPrimes_iff q).mp hq
      exact (Nat.coprime_primes (valid p (contains hp)).1 facts.2.2).mpr
        (fun equality => (not_le_of_gt (valid p (contains hp)).2) (equality ▸ facts.2.1))
    have childSubset (p : ℕ) (hp : p ∈ children) : insert p fixed ⊆ fixed ∪ children := by
      intro q hq
      rcases mem_insert.mp hq with rfl | inFixed
      · exact mem_union_right _ hp
      · exact mem_union_left _ inFixed
    have raw := sprintTailTerminal_prunedAP_le_GRH lengthLower even (bases ∪ extra) fixed childrenActive
      primeAuxiliary (separate.mono_right activeBound) allActive
      ((union_subset_union (by rfl) (union_subset_union (by rfl) activeBound)).trans supported) level
      (fun p hp => childLevel p (activeBound hp)) levelLarge
    have prune := sprintTailTerminal_block_pruning numberPositive even bases extra fixed childrenActive
      (fun p hp => primeAuxiliary p (mem_union_right _ hp)) (headSeparate subset_union_left)
      (fun p hp => headSeparate (childSubset p (activeBound hp)))
    have actualEq := sprintTailTerminal_filter_inactive (N := N) bases fixed children
      (fun p hp => (valid p (mem_union_right _ hp)).1)
    rw [actualEq]
    have triangle' := abs_add_le
      (sprintTailTerminalAPError N (bases ∪ extra) fixed childrenActive)
      (sprintTailTerminalAPError N bases fixed childrenActive -
        sprintTailTerminalAPError N (bases ∪ extra) fixed childrenActive)
    rw [show sprintTailTerminalAPError N (bases ∪ extra) fixed childrenActive +
        (sprintTailTerminalAPError N bases fixed childrenActive -
          sprintTailTerminalAPError N (bases ∪ extra) fixed childrenActive) =
        sprintTailTerminalAPError N bases fixed childrenActive by ring] at triangle'
    have child := sprintTailTerminal_childMass_mono activeBound childrenLarge
    have card : (childrenActive.card : ℝ) ≤ children.card := Nat.cast_le.mpr (card_le_card activeBound)
    exact (triangle'.trans (add_le_add raw prune)).trans (add_le_add
      (mul_le_mul_of_nonneg_left child (mul_nonneg (by norm_num) priceNN))
      (mul_le_mul_of_nonneg_right (add_le_add card le_rfl) (by positivity)))
  · rw [terminal_fixed_nonunit bases fixed children fixedUnit, abs_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) priceNN) childMassNN) (by positivity)

#print axioms sprintTailTerminal_AP_le_GRH

end

end UnifiedSievePilot
