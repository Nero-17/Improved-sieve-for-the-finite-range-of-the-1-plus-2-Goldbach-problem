import SprintCentralOrdinaryLateAPPrimitiveBlock
import SprintTailTerminalAPBound
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators
open private terminal_childDensity terminal_fixed_nonunit from SprintTailTerminalAPBound

noncomputable section

set_option maxHeartbeats 1400000 in
/-- GRH control on the signed physical block with any original pruning bases.
The auxiliary common pruning is charged separately, including every optional
child that could contribute. -/
theorem centralLate_AP_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 108 ≤ log (N : ℝ)) (even : Even N) (bases extra fixed children : Finset ℕ)
    (primeAuxiliary : ∀ p ∈ bases ∪ extra, p.Prime) (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 7 < p)
    (supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases ∪ extra)
    (level : log (modulus fixed : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9)
    (childLevel : ∀ p ∈ children, log (modulus (insert p fixed) : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9) :
    |sprintTailTerminalAPError N bases fixed children| ≤
      (5 / 2 : ℝ) * centralLateAPRate N (bases ∪ extra) * sprintTailTerminalChildMass children +
      ((children.card : ℝ) + 1) * ((extra.card : ℝ) * (log (N : ℝ) / 4)) := by
  let childrenActive := children.filter (fun p => ¬p ∣ N)
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lengthLower]
  have priceNN : 0 ≤ centralLateAPRate N (bases ∪ extra) := by
    unfold centralLateAPRate centralLateAPMainRate centralLateAPCorrection centralSingletonEffective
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
    have raw := centralLate_prunedAP_le lengthLower even (bases ∪ extra) fixed childrenActive
      primeAuxiliary (separate.mono_right activeBound) allActive
      ((union_subset_union (by rfl) (union_subset_union (by rfl) activeBound)).trans supported) level
      (fun p hp => childLevel p (activeBound hp))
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

#print axioms centralLate_AP_le

end
end UnifiedSievePilot
