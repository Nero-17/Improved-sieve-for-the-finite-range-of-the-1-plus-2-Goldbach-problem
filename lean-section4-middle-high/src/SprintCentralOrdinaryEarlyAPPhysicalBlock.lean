import SprintCentralOrdinaryEarlyAPPrimitive
import SprintTailTerminalAPBound
import SprintTailTerminalSecondary
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators
open private terminal_childDensity terminal_fixed_nonunit from SprintTailTerminalAPBound
open private centralEarly_conductorDiscount_lower from SprintCentralOrdinaryEarlyNormalization

noncomputable section

set_option maxHeartbeats 1400000 in
/-- GRH control on the signed physical block with any original pruning bases.
The auxiliary common pruning is charged separately, including every optional
child that could contribute. -/
theorem centralEarly_AP_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (even : Even N) (bases extra fixed children fullChildren : Finset ℕ)
    (primeAuxiliary : ∀ p ∈ bases ∪ extra, p.Prime) (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 11 ≤ p)
    (supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases ∪ extra)
    (many : 2 ≤ fixed.card) (childSupport : children ⊆ fullChildren)
    (fullLarge : ∀ p ∈ fullChildren, 11 ≤ p) (body : ℝ) (increment : ℕ → ℝ)
    (bodyPositive : 1 ≤ body) (level : body ≤ (centralEarlyTestedSlope : ℝ) * log (N : ℝ))
    (rawLevel : log (modulus fixed : ℝ) ≤ body)
    (incNonnegative : ∀ p ∈ fullChildren, 0 ≤ increment p)
    (childLevel : ∀ p ∈ children, log (modulus (insert p fixed) : ℝ) ≤ body + increment p)
    (childUpper : ∀ p ∈ children, body + increment p ≤ (centralEarlyTestedSlope : ℝ) * log (N : ℝ))
    (combined : ((50 / 193) * (body + log 105 / 2) - 0.0575) * sprintTailTerminalChildMass fullChildren +
        (50 / 193) * ∑ p ∈ fullChildren, (1 - ordinaryPrimeDensity p) * increment p ≤
      centralEarlyConductorDiscount (log (N : ℝ)) * sprintTailTerminalChildMass fullChildren) :
    |sprintTailTerminalAPError N bases fixed children| ≤
      (5 / 2 : ℝ) * centralEarlyAPMainRate N * sprintTailTerminalChildMass fullChildren +
      ((children.card : ℝ) + 1) *
        ((5 / 2) * centralLateAPCorrection N (bases ∪ extra) + (extra.card : ℝ) * (log (N : ℝ) / 4)) := by
  let childrenActive := children.filter (fun p => ¬p ∣ N)
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lengthLower]
  have childrenLarge (p : ℕ) (hp : p ∈ children) : 3 ≤ p := by
    have large := (valid p (mem_union_right _ hp)).2
    omega
  have fullThree (p : ℕ) (hp : p ∈ fullChildren) : 3 ≤ p := by have h := fullLarge p hp; omega
  have childMassNonnegative (set : Finset ℕ) (large : ∀ p ∈ set, 3 ≤ p) :
      0 ≤ sprintTailTerminalChildMass set := by
    unfold sprintTailTerminalChildMass
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun p hp =>
      ((terminal_childDensity (large p hp)).1.trans (terminal_childDensity (large p hp)).2))
  have discountNonnegative : 0 ≤ centralEarlyConductorDiscount (log (N : ℝ)) :=
    (by norm_num : (0 : ℝ) ≤ 10.625).trans (centralEarly_conductorDiscount_lower lengthLower)
  have log105NN : 0 ≤ log (105 : ℝ) := log_nonneg (by norm_num)
  let price : ℝ := (50 / 193) * (body + log 105 / 2) - 0.0575
  let coefficient : ℝ := (5 / 2) * sqrt (N : ℝ)
  let correction : ℝ := centralLateAPCorrection N (bases ∪ extra)
  have priceNN : 0 ≤ price := by unfold price; linarith only [bodyPositive, log105NN]
  have correctionNN : 0 ≤ correction := by unfold correction centralLateAPCorrection; positivity
  by_cases fixedUnit : N.Coprime (modulus fixed)
  · have activeBound : childrenActive ⊆ children := filter_subset _ _
    have allActive (p : ℕ) (hp : p ∈ fixed ∪ childrenActive) : p.Prime ∧ 11 ≤ p ∧ ¬p ∣ N := by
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
        (fun equality => (by have large := (valid p (contains hp)).2; have small := facts.2.1; omega))
    have childSubset (p : ℕ) (hp : p ∈ children) : insert p fixed ⊆ fixed ∪ children := by
      intro q hq
      rcases mem_insert.mp hq with rfl | inFixed
      · exact mem_union_right _ hp
      · exact mem_union_left _ inFixed
    have raw := centralEarly_prunedAP_le lengthLower even (bases ∪ extra) fixed childrenActive
      primeAuxiliary (separate.mono_right activeBound) allActive
      ((union_subset_union (by rfl) (union_subset_union (by rfl) activeBound)).trans supported)
      many body increment bodyPositive level rawLevel
      (fun p hp => incNonnegative p (childSupport (activeBound hp)))
      (fun p hp => childLevel p (activeBound hp)) (fun p hp => childUpper p (activeBound hp))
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
    have subsetFull := activeBound.trans childSupport
    have massFull := sprintTailTerminal_childMass_mono subsetFull fullThree
    have momentFull :
        (∑ p ∈ childrenActive, (1 - ordinaryPrimeDensity p) * increment p) ≤
          ∑ p ∈ fullChildren, (1 - ordinaryPrimeDensity p) * increment p :=
      sum_le_sum_of_subset_of_nonneg subsetFull (fun p hp _ =>
        mul_nonneg ((terminal_childDensity (fullThree p hp)).1.trans
          (terminal_childDensity (fullThree p hp)).2) (incNonnegative p hp))
    have main : price * sprintTailTerminalChildMass childrenActive +
        (50 / 193) * ∑ p ∈ childrenActive, (1 - ordinaryPrimeDensity p) * increment p ≤
        centralEarlyConductorDiscount (log (N : ℝ)) * sprintTailTerminalChildMass fullChildren :=
      (add_le_add (mul_le_mul_of_nonneg_left massFull priceNN)
        (mul_le_mul_of_nonneg_left momentFull (by norm_num))).trans combined
    have card : (childrenActive.card : ℝ) ≤ children.card := Nat.cast_le.mpr (card_le_card activeBound)
    have activeThree (p : ℕ) (hp : p ∈ childrenActive) := childrenLarge p (activeBound hp)
    have massCard := (sprintTailTerminal_childMass_le_card activeThree).trans (add_le_add card le_rfl)
    refine (triangle'.trans (add_le_add raw prune)).trans ?_
    calc
      _ = coefficient * (price * sprintTailTerminalChildMass childrenActive +
          (50 / 193) * ∑ p ∈ childrenActive, (1 - ordinaryPrimeDensity p) * increment p) +
          ((5 / 2 : ℝ) * correction) * sprintTailTerminalChildMass childrenActive +
          ((childrenActive.card : ℝ) + 1) * ((extra.card : ℝ) * (log (N : ℝ) / 4)) := by
        unfold coefficient price correction centralEarlyAPBodyRate
        ring
      _ ≤ coefficient * (centralEarlyConductorDiscount (log (N : ℝ)) * sprintTailTerminalChildMass fullChildren) +
          ((5 / 2 : ℝ) * correction) * ((children.card : ℝ) + 1) +
          ((children.card : ℝ) + 1) * ((extra.card : ℝ) * (log (N : ℝ) / 4)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left main (by unfold coefficient; positivity))
          (mul_le_mul_of_nonneg_left massCard (by positivity)))
          (mul_le_mul_of_nonneg_right (add_le_add card le_rfl) (by positivity))
      _ = _ := by unfold coefficient correction centralEarlyAPMainRate; ring
  · rw [terminal_fixed_nonunit bases fixed children fixedUnit, abs_zero]
    have fullNonnegative := childMassNonnegative fullChildren fullThree
    have mainNonnegative : 0 ≤ centralEarlyAPMainRate N := by
      unfold centralEarlyAPMainRate
      exact mul_nonneg (sqrt_nonneg _) discountNonnegative
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) mainNonnegative) fullNonnegative) (by positivity)

#print axioms centralEarly_AP_le

end
end UnifiedSievePilot
