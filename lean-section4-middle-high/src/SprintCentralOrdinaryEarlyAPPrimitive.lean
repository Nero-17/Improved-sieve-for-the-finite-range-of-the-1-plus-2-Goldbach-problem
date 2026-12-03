import SprintCentralOrdinaryEarlyAPHead
import SprintCentralOrdinaryEarlyAPLinear

namespace UnifiedSievePilot

open Finset Real ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical BigOperators

noncomputable section

def centralEarlyAPMainRate (N : ℕ) : ℝ :=
  sqrt (N : ℝ) * centralEarlyConductorDiscount (log (N : ℝ))

def centralEarlyAPBodyRate (N : ℕ) (bases : Finset ℕ) (bodyLog : ℝ) : ℝ :=
  sqrt (N : ℝ) * ((50 / 193) * (bodyLog + log 105 / 2) - 0.0575) +
    centralLateAPCorrection N bases

def centralEarlyAPChildLogMoment (children : Finset ℕ) : ℝ :=
  ∑ p ∈ children, (1 - ordinaryPrimeDensity p) * log (p : ℝ)

private theorem centralEarly_AP_fixed_density {fixed : Finset ℕ}
    (many : 2 ≤ fixed.card) (large : ∀ p ∈ fixed, p.Prime ∧ 11 ≤ p) :
    (∏ p ∈ fixed, ordinaryPrimeDensity p) ≤ 1 / 120 := by
  obtain ⟨p, hp, q, hq, distinct⟩ := Finset.one_lt_card.mp (show 1 < fixed.card by omega)
  have subset : ({p,q} : Finset ℕ) ⊆ fixed := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have density (r : ℕ) (hr : r ∈ fixed) : 0 ≤ ordinaryPrimeDensity r ∧ ordinaryPrimeDensity r ≤ 1 := by
    have bound : (11 : ℝ) ≤ r := by exact_mod_cast (large r hr).2
    unfold ordinaryPrimeDensity
    exact ⟨div_nonneg zero_le_one (by linarith only [bound]),
      (div_le_one (by linarith only [bound])).mpr (by linarith only [bound])⟩
  have pairBound (first second : ℕ) (hFirst : first ∈ fixed) (hSecond : second ∈ fixed)
      (order : first < second) : ordinaryPrimeDensity first * ordinaryPrimeDensity second ≤ 1 / 120 := by
    have firstAtLeast : (11 : ℝ) ≤ first := by exact_mod_cast (large first hFirst).2
    have secondAtLeastNat : 13 ≤ second := by
      have primeSecond := (large second hSecond).1
      by_contra small
      have twelve : 12 ≤ second := by have one := (large first hFirst).2; omega
      interval_cases second <;> norm_num at primeSecond
    have secondAtLeast : (13 : ℝ) ≤ second := by exact_mod_cast secondAtLeastNat
    have firstPrice : ordinaryPrimeDensity first ≤ 1 / 10 := by
      unfold ordinaryPrimeDensity
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [firstAtLeast])
    have secondPrice : ordinaryPrimeDensity second ≤ 1 / 12 := by
      unfold ordinaryPrimeDensity
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [secondAtLeast])
    exact (mul_le_mul firstPrice secondPrice (density second hSecond).1 (by norm_num)).trans_eq (by norm_num)
  have comparison := prod_le_prod_of_subset_of_le_one₀ subset
    (fun r hr => (density r hr).1) (fun r hr _ => (density r hr).2)
  refine comparison.trans ?_
  rw [prod_insert (by simpa only [mem_singleton] using distinct), prod_singleton]
  rcases lt_or_gt_of_ne distinct with first | second
  · exact pairBound p q hp hq first
  · rw [mul_comm]
    exact pairBound q p hq hp second

set_option maxHeartbeats 1700000 in
/-- Charge the visible child log separately from the body log.
Two mandatory primes keep the principal pole below its required share. -/
theorem centralEarly_prunedAP_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (even : Even N) (bases fixed children : Finset ℕ)
    (primeBases : ∀ p ∈ bases, p.Prime) (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 11 ≤ p ∧ ¬p ∣ N)
    (supported : ordinaryActiveHead N ∪ (fixed ∪ children) ⊆ bases)
    (many : 2 ≤ fixed.card) (body : ℝ) (increment : ℕ → ℝ)
    (bodyPositive : 1 ≤ body)
    (level : body ≤ (centralEarlyTestedSlope : ℝ) * log (N : ℝ))
    (rawLevel : log (modulus fixed : ℝ) ≤ body)
    (incrementNN : ∀ p ∈ children, 0 ≤ increment p)
    (childLevel : ∀ p ∈ children, log (modulus (insert p fixed) : ℝ) ≤ body + increment p)
    (childUpper : ∀ p ∈ children, body + increment p ≤ (centralEarlyTestedSlope : ℝ) * log (N : ℝ)) :
    |sprintTailTerminalAPError N bases fixed children| ≤
      (5 / 2 : ℝ) * centralEarlyAPBodyRate N bases body * sprintTailTerminalChildMass children +
      ((5 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)) *
        ∑ p ∈ children, (1 - ordinaryPrimeDensity p) * increment p := by
  let head := ordinaryActiveHead N
  let price := (5 / 2 : ℝ) * (sqrt (N : ℝ) * ((50 / 193) * (body + log 105 / 2) - 1 / 16) +
    centralLateAPCorrection N bases)
  let pole := (5 / 2 : ℝ) * sqrt (N : ℝ) * (3 / 5)
  let fee := fun p : ℕ => ((5 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)) * increment p
  have validAll (p : ℕ) (hp : p ∈ head ∪ (fixed ∪ children)) : p.Prime ∧ 3 ≤ p ∧ ¬p ∣ N := by
    rcases mem_union.mp hp with inHead | inTail
    · have facts := (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp inHead).1
      exact ⟨facts.2.2, facts.1, (mem_filter.mp inHead).2⟩
    · obtain ⟨prime, large, active⟩ := valid p inTail
      exact ⟨prime, by omega, active⟩
  have each (selected : Finset ℕ) (included : selected ⊆ fixed ∪ children) {height : ℝ}
      (heightLower : 1 ≤ height) (heightUpper : height ≤ (centralEarlyTestedSlope : ℝ) * log (N : ℝ))
      (selectedLevel : log (modulus selected : ℝ) ≤ height) :=
    centralEarly_centeredError_le bases selected lower primeBases
      (disjoint_left.mpr fun p hp hs => by
        have headBound := ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp hp).1).2.1
        have tailBound := (valid p (included hs)).2.1
        omega)
      ((union_subset_union (by rfl) included).trans supported)
      (fun p hp => validAll p (union_subset_union (by rfl) included hp))
      heightLower heightUpper selectedLevel
  have monoLevel {smaller larger : Finset ℕ} (subset : smaller ⊆ larger) (inUniverse : larger ⊆ fixed ∪ children) :
      log (modulus smaller : ℝ) ≤ log (modulus larger : ℝ) := by
    have smallPositive : 0 < modulus smaller := prod_pos fun p hp => (valid p (inUniverse (subset hp))).1.pos
    have largePositive : 0 < modulus larger := prod_pos fun p hp => (valid p (inUniverse hp)).1.pos
    have divides : modulus smaller ∣ modulus larger := prod_dvd_prod_of_subset _ _ _ subset
    exact log_le_log (Nat.cast_pos.mpr smallPositive) (Nat.cast_le.mpr (Nat.le_of_dvd largePositive divides))
  have childSubset {p : ℕ} (present : p ∈ children) : insert p fixed ⊆ fixed ∪ children := by
    intro q hq
    rcases mem_insert.mp hq with rfl | inFixed
    · exact mem_union_right _ present
    · exact mem_union_left _ inFixed
  have core (selected : Finset ℕ) (hs : selected ⊆ fixed) :
      ‖sprintTailTerminalCenteredError N bases selected‖ ≤
        (price + if selected = ∅ then pole else 0) * ∏ p ∈ selected, ((p : ℝ) - 2) := by
    have h := each selected (hs.trans subset_union_left) bodyPositive level ((monoLevel hs subset_union_left).trans rawLevel)
    refine h.trans_eq ?_
    by_cases empty : selected = ∅
    · simp only [ite_eq_left empty, price, pole]
      ring
    · simp only [ite_eq_right empty, price, pole]
      ring
  have addChild (selected : Finset ℕ) (hs : selected ⊆ fixed) (p : ℕ) (hp : p ∈ children) :
      ‖sprintTailTerminalCenteredError N bases (insert p selected)‖ ≤
        (price + fee p) * ∏ q ∈ insert p selected, ((q : ℝ) - 2) := by
    have included := insert_subset_insert p hs
    have sub := childSubset hp
    have childPositive : 1 ≤ body + increment p := by linarith only [bodyPositive, incrementNN p hp]
    have h := each (insert p selected) (included.trans sub) childPositive (childUpper p hp) ((monoLevel included sub).trans (childLevel p hp))
    have notEmpty : insert p selected ≠ ∅ := by simp
    refine h.trans_eq ?_
    rw [ite_eq_right notEmpty]
    unfold price fee
    ring
  have bound := centralEarly_terminalLinear_norm_le fixed children separate
    (fun p hp => by have h := (valid p hp).2.1; omega)
    (sprintTailTerminalCenteredError N bases) price pole fee (by unfold pole; positivity) core addChild
  rw [← sprintTailTerminal_signedAP_eq_centered even bases fixed children separate
    (fun p hp => ⟨(valid p hp).1, by have h := (valid p hp).2.1; omega, (valid p hp).2.2⟩),
    Complex.norm_real, Real.norm_eq_abs] at bound
  have density := centralEarly_AP_fixed_density many (fun p hp =>
    ⟨(valid p (mem_union_left _ hp)).1, (valid p (mem_union_left _ hp)).2.1⟩)
  have massPos : 0 ≤ sprintTailTerminalChildMass children := by
    unfold sprintTailTerminalChildMass
    apply add_nonneg (abs_nonneg _) (sum_nonneg fun p hp => ?_)
    have h : (11 : ℝ) ≤ p := by exact_mod_cast (valid p (mem_union_right _ hp)).2.1
    unfold ordinaryPrimeDensity
    exact sub_nonneg.mpr ((div_le_one (by linarith only [h])).mpr (by linarith only [h]))
  have feeEq : (∑ p ∈ children, (1 - ordinaryPrimeDensity p) * fee p) =
      ((5 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)) *
        ∑ p ∈ children, (1 - ordinaryPrimeDensity p) * increment p := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by unfold fee; ring)
  refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left density (by unfold pole; positivity))) massPos) le_rfl).trans_eq ?_)
  rw [feeEq]
  unfold price pole centralEarlyAPBodyRate
  ring

#print axioms centralEarly_prunedAP_le

end
end UnifiedSievePilot
