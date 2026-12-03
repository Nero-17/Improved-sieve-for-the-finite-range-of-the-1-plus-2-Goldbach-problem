import SprintCentralOrdinaryLateAPHeadMean
import SprintTailTerminalBlockPrice

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 1300000 in
theorem centralLate_prunedAP_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 108 ≤ log (N : ℝ)) (even : Even N) (bases fixed children : Finset ℕ)
    (primeBases : ∀ p ∈ bases, p.Prime) (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 7 < p ∧ ¬p ∣ N)
    (supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases)
    (level : log (modulus fixed : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9)
    (childLevel : ∀ p ∈ children, log (modulus (insert p fixed) : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9) :
    |sprintTailTerminalAPError N bases fixed children| ≤
      (5 / 2 : ℝ) * centralLateAPRate N bases * sprintTailTerminalChildMass children := by
  let head := ordinaryActiveHead N
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lengthLower]
  have price : 0 ≤ centralLateAPRate N bases := by
    unfold centralLateAPRate centralLateAPMainRate centralLateAPCorrection centralSingletonEffective
    positivity
  have validAll (p : ℕ) (hp : p ∈ head ∪ (fixed ∪ children)) : p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N := by
    rcases mem_union.mp hp with inHead | inTail
    · have facts := (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp inHead).1
      exact ⟨facts.2.2, facts.1, (mem_filter.mp inHead).2⟩
    · obtain ⟨prime, large, active⟩ := valid p inTail
      exact ⟨prime, by omega, active⟩
  have each (selected : Finset ℕ) (included : selected ⊆ fixed ∪ children)
      (selectedLevel : log (modulus selected : ℝ) ≤ centralSingletonEffective * log (N : ℝ) - 2.9) :
      ‖sprintTailTerminalCenteredError N bases selected‖ ≤
        (5 / 2 : ℝ) * centralLateAPRate N bases * ∏ p ∈ selected, ((p : ℝ) - 2) := by
    have selectedSub : head ∪ selected ⊆ head ∪ (fixed ∪ children) := union_subset_union (by rfl) included
    have headSeparate : Disjoint head selected := disjoint_left.mpr fun p hp hs =>
      (not_lt_of_ge ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp hp).1).2.1) (valid p (included hs)).2.1
    exact centralLate_centeredError_le bases selected lengthLower primeBases headSeparate
      (selectedSub.trans supported) (fun p hp => validAll p (selectedSub hp)) selectedLevel
  have monoLevel {smaller larger : Finset ℕ} (subset : smaller ⊆ larger) (inUniverse : larger ⊆ fixed ∪ children) :
      log (modulus smaller : ℝ) ≤ log (modulus larger : ℝ) := by
    have productPrime {support : Finset ℕ} (sub : support ⊆ fixed ∪ children) :
        ∀ p ∈ support, p.Prime := fun p hp => (valid p (sub hp)).1
    have smallPositive : 0 < modulus smaller := prod_pos fun p hp =>
      (productPrime (subset.trans inUniverse) p hp).pos
    have largePositive : 0 < modulus larger := prod_pos fun p hp => (productPrime inUniverse p hp).pos
    have divides : modulus smaller ∣ modulus larger :=
      prod_dvd_prod_of_subset _ _ _ subset
    exact log_le_log (Nat.cast_pos.mpr smallPositive) (Nat.cast_le.mpr (Nat.le_of_dvd largePositive divides))
  have childSubset {p : ℕ} (present : p ∈ children) : insert p fixed ⊆ fixed ∪ children := by
    intro q hq
    rcases mem_insert.mp hq with rfl | inFixed
    · exact mem_union_right _ present
    · exact mem_union_left _ inFixed
  have childMono {selected : Finset ℕ} (subset : selected ⊆ fixed) (p : ℕ) :
      insert p selected ⊆ insert p fixed := by
    intro q hq
    rcases mem_insert.mp hq with rfl | inSmall
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (subset inSmall)
  have bound := sprintTailTerminal_linear_norm_le fixed children separate
    (fun p hp => by have large := (valid p hp).2.1; omega)
    (sprintTailTerminalCenteredError N bases) (mul_nonneg (by norm_num) price)
    (fun selected subset => each selected (subset.trans subset_union_left)
      ((monoLevel subset subset_union_left).trans level))
    (fun selected subset p hp => each (insert p selected) ((childMono subset p).trans (childSubset hp))
      ((monoLevel (childMono subset p) (childSubset hp)).trans (childLevel p hp)))
  rw [← sprintTailTerminal_signedAP_eq_centered even bases fixed children separate valid, Complex.norm_real,
    Real.norm_eq_abs] at bound
  exact bound

#print axioms centralLate_prunedAP_le

end
end UnifiedSievePilot
