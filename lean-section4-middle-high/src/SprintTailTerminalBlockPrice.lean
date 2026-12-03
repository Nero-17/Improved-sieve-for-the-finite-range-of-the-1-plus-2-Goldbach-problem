import SprintTailTerminalHeadPrice

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

def sprintTailTerminalChildMass (children : Finset ℕ) : ℝ :=
  |sprintTailTerminalChildConstant children| + ∑ p ∈ children, (1 - ordinaryPrimeDensity p)

private theorem terminal_density_pos {p : ℕ} (large : 3 ≤ p) :
    0 ≤ ordinaryPrimeDensity p ∧ 0 ≤ 1 - ordinaryPrimeDensity p := by
  have lower : (3 : ℝ) ≤ p := by exact_mod_cast large
  have positive : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [lower]
  unfold ordinaryPrimeDensity
  exact ⟨div_nonneg zero_le_one positive.le, sub_nonneg.mpr ((div_le_one positive).mpr (by linarith only [lower]))⟩

private theorem terminal_weight_cancel (fixed : Finset ℕ) (large : ∀ p ∈ fixed, 3 ≤ p) :
    (∏ p ∈ fixed, ordinaryPrimeDensity p) *
      (∑ selected ∈ fixed.powerset, ∏ p ∈ selected, ((p : ℝ) - 2)) = 1 := by
  rw [← prod_one_add, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have lower : (3 : ℝ) ≤ p := by exact_mod_cast large p hp
  unfold ordinaryPrimeDensity
  rw [show (1 : ℝ) + ((p : ℝ) - 2) = (p : ℝ) - 1 by ring,
    div_mul_cancel₀ _ (by linarith only [lower])]

set_option maxHeartbeats 1400000 in
/-- The optional child changes its constant coefficient before norms are
taken. The fixed mandatory prime weights sum to one. -/
theorem sprintTailTerminal_linear_norm_le (fixed children : Finset ℕ)
    (separate : Disjoint fixed children) (large : ∀ p ∈ fixed ∪ children, 3 ≤ p)
    (column : Finset ℕ → ℂ) {price : ℝ} (nonnegative : 0 ≤ price)
    (each : ∀ selected ⊆ fixed, ‖column selected‖ ≤ price * ∏ p ∈ selected, ((p : ℝ) - 2))
    (eachChild : ∀ selected ⊆ fixed, ∀ q ∈ children,
      ‖column (insert q selected)‖ ≤ price * ∏ p ∈ insert q selected, ((p : ℝ) - 2)) :
    ‖sprintTailTerminalLinear fixed children column‖ ≤ price * sprintTailTerminalChildMass children := by
  let weights (selected : Finset ℕ) := ∏ p ∈ selected, ((p : ℝ) - 2)
  let constant := sprintTailTerminalChildConstant children
  let mass := sprintTailTerminalChildMass children
  let base := ∏ p ∈ fixed, ordinaryPrimeDensity p
  have baseNN : 0 ≤ base := prod_nonneg fun p hp => (terminal_density_pos (large p (mem_union_left _ hp))).1
  have vector (selected : Finset ℕ) (member : selected ∈ fixed.powerset) :
      ‖(constant : ℂ) * column selected +
        ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected)‖ ≤
        price * (weights selected) * mass := by
    have selectedSub := mem_powerset.mp member
    have first : ‖(constant : ℂ) * column selected‖ ≤ price * weights selected * |constant| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (each selected selectedSub) (abs_nonneg constant)).trans_eq (by
        change |constant| * (price * weights selected) = _
        ring)
    have last : ‖∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected)‖ ≤
        (price * weights selected) * (∑ p ∈ children, (1 - ordinaryPrimeDensity p)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have pLarge := large p (mem_union_right _ hp)
      have pReal : (3 : ℝ) ≤ p := by exact_mod_cast pLarge
      have density := (terminal_density_pos pLarge).1
      have fresh : p ∉ selected := fun hm => disjoint_left.mp separate (selectedSub hm) hp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg density]
      refine (mul_le_mul_of_nonneg_left (eachChild selected selectedSub p hp) density).trans_eq ?_
      rw [prod_insert fresh]
      unfold ordinaryPrimeDensity weights
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [pReal]] <;> ring
    exact ((norm_add_le _ _).trans (add_le_add first last)).trans_eq (by unfold mass sprintTailTerminalChildMass constant; ring)
  unfold sprintTailTerminalLinear
  rw [norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg baseNN]
  have summed : ‖∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card *
      ((constant : ℂ) * column selected +
        ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected))‖ ≤
        ∑ selected ∈ fixed.powerset, price * weights selected * mass := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro selected member
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact vector selected member
  refine (mul_le_mul_of_nonneg_left summed baseNN).trans_eq ?_
  have balance := terminal_weight_cancel fixed (fun p hp => large p (mem_union_left _ hp))
  change base * (∑ selected ∈ fixed.powerset, weights selected) = 1 at balance
  have pull : (∑ selected ∈ fixed.powerset, price * weights selected * mass) =
      (price * mass) * ∑ selected ∈ fixed.powerset, weights selected := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [pull, mul_left_comm base, balance, mul_one]

set_option maxHeartbeats 1300000 in
theorem sprintTailTerminal_prunedAP_le_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (even : Even N) (bases fixed children : Finset ℕ)
    (primeBases : ∀ p ∈ bases, p.Prime) (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 7 < p ∧ ¬p ∣ N)
    (supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases)
    {logBound : ℝ} (level : log (modulus (ordinaryActiveHead N ∪ fixed) : ℝ) ≤ logBound)
    (childLevel : ∀ p ∈ children, log (modulus (ordinaryActiveHead N ∪ insert p fixed) : ℝ) ≤ logBound)
    (levelLarge : logBound ≤ (3 / 5) * log (N : ℝ)) :
    |sprintTailTerminalAPError N bases fixed children| ≤
      (5 / 2 : ℝ) * sprintTailTerminalCharacterPrice N bases logBound * sprintTailTerminalChildMass children := by
  let head := ordinaryActiveHead N
  have logNN : 0 ≤ logBound := (log_natCast_nonneg _).trans level
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [lengthLower]
  have price : 0 ≤ sprintTailTerminalCharacterPrice N bases logBound := by
    unfold sprintTailTerminalCharacterPrice
    positivity
  have validAll (p : ℕ) (hp : p ∈ head ∪ (fixed ∪ children)) : p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N := by
    rcases mem_union.mp hp with inHead | inTail
    · have facts := (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp inHead).1
      exact ⟨facts.2.2, facts.1, (mem_filter.mp inHead).2⟩
    · obtain ⟨prime, large, active⟩ := valid p inTail
      exact ⟨prime, by omega, active⟩
  have each (selected : Finset ℕ) (included : selected ⊆ fixed ∪ children)
      (selectedLevel : log (modulus (head ∪ selected) : ℝ) ≤ logBound) :
      ‖sprintTailTerminalCenteredError N bases selected‖ ≤
        (5 / 2 : ℝ) * sprintTailTerminalCharacterPrice N bases logBound * ∏ p ∈ selected, ((p : ℝ) - 2) := by
    have selectedSub : head ∪ selected ⊆ head ∪ (fixed ∪ children) := union_subset_union (by rfl) included
    have headSeparate : Disjoint head selected := disjoint_left.mpr fun p hp hs =>
      (not_lt_of_ge ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp hp).1).2.1) (valid p (included hs)).2.1
    exact sprintTailTerminal_centeredError_le_GRH bases selected lengthLower primeBases headSeparate
      (selectedSub.trans supported) (fun p hp => validAll p (selectedSub hp)) selectedLevel levelLarge
  have monoLevel {smaller larger : Finset ℕ} (subset : smaller ⊆ larger) (inUniverse : larger ⊆ fixed ∪ children) :
      log (modulus (head ∪ smaller) : ℝ) ≤ log (modulus (head ∪ larger) : ℝ) := by
    have productPrime {support : Finset ℕ} (sub : support ⊆ fixed ∪ children) :
        ∀ p ∈ head ∪ support, p.Prime := fun p hp => (validAll p (union_subset_union (by rfl) sub hp)).1
    have smallPositive : 0 < modulus (head ∪ smaller) := prod_pos fun p hp =>
      (productPrime (subset.trans inUniverse) p hp).pos
    have largePositive : 0 < modulus (head ∪ larger) := prod_pos fun p hp => (productPrime inUniverse p hp).pos
    have divides : modulus (head ∪ smaller) ∣ modulus (head ∪ larger) :=
      prod_dvd_prod_of_subset _ _ _ (union_subset_union (by rfl) subset)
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

#print axioms sprintTailTerminal_prunedAP_le_GRH

end

end UnifiedSievePilot
