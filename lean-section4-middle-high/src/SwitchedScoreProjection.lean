import SieveScore
import SwitchedPhysical

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

def switchedHeadIndicator (N complement : ℕ) : ℝ :=
  if ∀ p ∈ ({3, 5, 7} : Finset ℕ), ¬p ∣ N → ¬p ∣ complement then 1 else 0

private theorem switchedHeadIndicator_eq_one {N complement : ℕ}
    (prime : complement.Prime) (above : 7 < complement) :
    switchedHeadIndicator N complement = 1 := by
  apply if_pos
  intro p member _ divides
  simp only [mem_insert, mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · have equality := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp divides
    omega
  · have equality := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp divides
    omega
  · have equality := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) prime).mp divides
    omega

def switchedPhysicalTripleCharge (N radius p : ℕ) : ℝ :=
  let length := log (N : ℝ)
  let m := N - p
  if Squarefree m ∧ m.primeFactors.card = 3 ∧
      ∀ q ∈ m.primeFactors, exp ((3 / 32) * length) < (q : ℝ) then
    (∑ q ∈ m.primeFactors, ∑ r ∈ m.primeFactors, ∑ s ∈ m.primeFactors,
      if q ≠ r ∧ q ≠ s ∧ r ≠ s then
        (1 - revisedUpperLongWeight length q / 3) * revisedUpperLongWeight length r *
          revisedUpperLongWeight length s *
          (switchedHeadIndicator N p * switchedPhysicalSquare N radius q r s) else 0) / 4
  else 0

/-- The actual ordered switch over the prime complements beyond the moving
Selberg radius can be replaced by the full physical Selberg expression. -/
theorem switchedTripleCharge_le_physical {N p : ℕ}
    (lengthPositive : 0 < log (N : ℝ)) (prime : p.Prime) (below : p < N)
    (cutoffLower : 3 < exp ((3 / 32) * log (N : ℝ)))
    (radiusLower : 7 ≤ ⌊switchedRadius (log (N : ℝ))⌋₊)
    (above : ⌊switchedRadius (log (N : ℝ))⌋₊ < p) :
    revisedUpperTripleCharge (log (N : ℝ)) (N - p) ≤
      switchedPhysicalTripleCharge N ⌊switchedRadius (log (N : ℝ))⌋₊ p := by
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  have radiusLe : (radius : ℝ) ≤ switchedRadius length :=
    Nat.floor_le (switchedRadius_pos length).le
  unfold revisedUpperTripleCharge switchedPhysicalTripleCharge
  dsimp only
  split_ifs with admissible
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro q qMember
    apply sum_le_sum
    intro r rMember
    apply sum_le_sum
    intro s sMember
    by_cases distinct : q ≠ r ∧ q ≠ s ∧ r ≠ s
    · rw [if_pos distinct, if_pos distinct]
      rcases distinct with ⟨qneR, qneS, rneS⟩
      by_cases rZero : revisedUpperLongWeight length r = 0
      · simp [length] at rZero
        simp [rZero]
      by_cases sZero : revisedUpperLongWeight length s = 0
      · simp [length] at sZero
        simp [sZero]
      have qPrime := Nat.prime_of_mem_primeFactors qMember
      have rPrime := Nat.prime_of_mem_primeFactors rMember
      have sPrime := Nat.prime_of_mem_primeFactors sMember
      have factorSet : ({q, r, s} : Finset ℕ) = (N - p).primeFactors := by
        apply eq_of_subset_of_card_le
        · intro t member
          simp only [mem_insert, mem_singleton] at member
          rcases member with rfl | rfl | rfl <;> assumption
        · rw [admissible.2.1]
          simp [qneR, qneS, rneS]
      have product : q * r * s = N - p := by
        rw [← Nat.prod_primeFactors_of_squarefree admissible.1, ← factorSet]
        simp [qneR, qneS, rneS, mul_assoc]
      have complement : N - q * r * s = p := by rw [product]; omega
      have qLargeReal := cutoffLower.trans (admissible.2.2 q qMember)
      have qLarge : 3 < q := by exact_mod_cast qLargeReal
      have longAbove (t : ℕ) (tPrime : t.Prime)
          (nonzero : revisedUpperLongWeight length t ≠ 0) : radius < t := by
        have realAbove : exp (31 * length / 96) < (t : ℝ) := by
          by_contra! tooSmall
          apply nonzero
          apply revisedUpperLongWeight_eq_zero lengthPositive tPrime.pos
          convert tooSmall using 2 <;> ring
        exact_mod_cast radiusLe.trans_lt ((switchedRadius_lt_longGate lengthPositive).trans realAbove)
      have radiusPositive : 0 < radius :=
        (show 0 < (7 : ℕ) by decide).trans_le radiusLower
      have square := switchedPhysicalSquare_ge_one (N := N)
        radiusPositive qPrime rPrime sPrime qLarge
        (longAbove r rPrime rZero) (longAbove s sPrime sZero)
        (by simpa only [complement] using prime)
        (by simpa only [complement] using above)
      rw [switchedHeadIndicator_eq_one prime (show 7 < p by omega), one_mul]
      apply le_mul_of_one_le_right _ square
      exact mul_nonneg (mul_nonneg (by linarith [revisedUpperLongWeight_le_one length q])
        (revisedUpperLongWeight_nonneg length r)) (revisedUpperLongWeight_nonneg length s)
    · simp [distinct]
  · exact le_rfl

set_option maxHeartbeats 1000000 in
/-- Split the genuine switched score into the exact small-prime sum and
the virtually normalized Selberg sum at the moving radius. -/
theorem actualSwitchedScore_le_physical_budget {N : ℕ}
    (lengthPositive : 0 < log (N : ℝ))
    (cutoffLower : 3 < exp ((3 / 32) * log (N : ℝ)))
    (radiusLower : 7 ≤ ⌊switchedRadius (log (N : ℝ))⌋₊) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    actualSwitchedScore N ≤
      (∑ p ∈ (siftedPrimeInputs N).filter (· ≤ radius), quadraticPrimeWeight N p *
        revisedUpperTripleCharge (log (N : ℝ)) (N - p)) +
      ∑ p ∈ (siftedPrimeInputs N).filter (fun p => ¬p ≤ radius), quadraticPrimeWeight N p *
        switchedPhysicalTripleCharge N radius p := by
  intro radius
  unfold actualSwitchedScore
  let term (p : ℕ) := quadraticPrimeWeight N p * revisedUpperTripleCharge (log (N : ℝ)) (N - p)
  have largeBound :
      (∑ p ∈ (siftedPrimeInputs N).filter (fun p => ¬p ≤ radius), term p) ≤
      ∑ p ∈ (siftedPrimeInputs N).filter (fun p => ¬p ≤ radius), quadraticPrimeWeight N p *
        switchedPhysicalTripleCharge N radius p := by
    apply sum_le_sum
    intro p member
    have ⟨sifted, above⟩ := Finset.mem_filter.mp member
    have ⟨inRange, prime, _, _, _⟩ := Finset.mem_filter.mp sifted
    have below := Finset.mem_range.mp inRange
    have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have ratio : (p : ℝ) / N ≤ 1 :=
      (div_le_one positive).mpr (by exact_mod_cast below.le)
    have weight : 0 ≤ quadraticPrimeWeight N p :=
      mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast prime.one_le)) (by positivity))
        (sub_nonneg.mpr ratio)
    exact mul_le_mul_of_nonneg_left
      (switchedTripleCharge_le_physical lengthPositive prime below cutoffLower radiusLower
        (lt_of_not_ge above)) weight
  have split := Finset.sum_filter_add_sum_filter_not (siftedPrimeInputs N) (· ≤ radius) term
  rw [← split]
  exact add_le_add_right largeBound _

theorem switchedTripleCharge_le_three_halves (length : ℝ) (m : ℕ) :
    revisedUpperTripleCharge length m ≤ 3 / 2 := by
  unfold revisedUpperTripleCharge
  split_ifs with valid
  · obtain ⟨q, qMember⟩ := card_pos.mp (by omega : 0 < m.primeFactors.card)
    have erased : (m.primeFactors.erase q).card = 2 := by
      rw [card_erase_of_mem qMember, valid.2.1]
    obtain ⟨r, s, rneS, rest⟩ := card_eq_two.mp erased
    have factors := insert_erase qMember
    rw [rest] at factors
    have qNotIn : q ∉ ({r, s} : Finset ℕ) := by rw [← rest]; simp
    have qneR : q ≠ r := by intro eq; exact qNotIn (by simp [eq])
    have qneS : q ≠ s := by intro eq; exact qNotIn (by simp [eq])
    have rNotIn : r ∉ ({s} : Finset ℕ) := by simpa only [Finset.mem_singleton] using rneS
    have count : (∑ q ∈ m.primeFactors, ∑ r ∈ m.primeFactors, ∑ s ∈ m.primeFactors,
        if q ≠ r ∧ q ≠ s ∧ r ≠ s then (1 : ℝ) else 0) = 6 := by
      rw [← factors]
      simp only [Finset.sum_insert qNotIn, Finset.sum_insert rNotIn, Finset.sum_singleton]
      norm_num [qneR, qneS, rneS, Ne.symm qneR, Ne.symm qneS, Ne.symm rneS]
    have bounded : (∑ q ∈ m.primeFactors, ∑ r ∈ m.primeFactors, ∑ s ∈ m.primeFactors,
        if q ≠ r ∧ q ≠ s ∧ r ≠ s then
          (1 - revisedUpperLongWeight length q / 3) * revisedUpperLongWeight length r *
            revisedUpperLongWeight length s else 0) ≤ 6 := by
      rw [← count]
      apply sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      split_ifs
      · have qUpper : 1 - revisedUpperLongWeight length q / 3 ≤ 1 := by
          linarith [revisedUpperLongWeight_nonneg length q]
        have qNonnegative : 0 ≤ 1 - revisedUpperLongWeight length q / 3 := by
          linarith [revisedUpperLongWeight_le_one length q]
        calc
          _ ≤ (1 - revisedUpperLongWeight length q / 3) *
              revisedUpperLongWeight length s :=
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right qNonnegative (revisedUpperLongWeight_le_one length r))
              (revisedUpperLongWeight_nonneg length s)
          _ ≤ 1 - revisedUpperLongWeight length q / 3 :=
            mul_le_of_le_one_right qNonnegative (revisedUpperLongWeight_le_one length s)
          _ ≤ _ := qUpper
      · exact le_rfl
    linarith
  · norm_num

/-- Bound the omitted actual prime inputs using the length-dependent quadratic
weight and the six orderings. This holds for every integral endpoint. -/
theorem switchedSmallComplement_le {N radius : ℕ} (NPositive : 0 < N) :
    (∑ p ∈ (siftedPrimeInputs N).filter (· ≤ radius), quadraticPrimeWeight N p *
        revisedUpperTripleCharge (log (N : ℝ)) (N - p)) ≤
      (3 / 2) * log (N : ℝ) * ((radius : ℝ) ^ 2 / N) := by
  let selected := (siftedPrimeInputs N).filter (· ≤ radius)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have lengthNonnegative : 0 ≤ log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast NPositive)
  have cardBound : selected.card ≤ radius := by
    calc
      _ ≤ (Icc 1 radius).card := by
        apply card_le_card
        intro p member
        obtain ⟨sifted, past⟩ := mem_filter.mp member
        exact mem_Icc.mpr ⟨(mem_filter.mp sifted).2.1.one_le, past⟩
      _ = radius := by simp
  have point (p : ℕ) (member : p ∈ selected) :
      quadraticPrimeWeight N p * revisedUpperTripleCharge (log (N : ℝ)) (N - p) ≤
        log (N : ℝ) * ((radius : ℝ) / N) * (3 / 2) := by
    obtain ⟨sifted, notAbove⟩ := mem_filter.mp member
    obtain ⟨inRange, prime, _, _, _⟩ := mem_filter.mp sifted
    have below := mem_range.mp inRange
    have logNonnegative : 0 ≤ log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast prime.one_le)
    have logBound := Real.log_le_log (Nat.cast_pos.mpr prime.pos)
      (by exact_mod_cast below.le : (p : ℝ) ≤ N)
    have fraction : 0 ≤ (p : ℝ) / N := by positivity
    have fractionLe : (p : ℝ) / N ≤ 1 :=
      (div_le_one castPositive).mpr (by exact_mod_cast below.le)
    have weightNonnegative : 0 ≤ quadraticPrimeWeight N p :=
      mul_nonneg (mul_nonneg logNonnegative fraction) (sub_nonneg.mpr fractionLe)
    have weightBound : quadraticPrimeWeight N p ≤ log (N : ℝ) * ((radius : ℝ) / N) := by
      unfold quadraticPrimeWeight
      apply (mul_le_of_le_one_right (mul_nonneg logNonnegative fraction) (by linarith)).trans
      exact mul_le_mul logBound (div_le_div_of_nonneg_right (by exact_mod_cast notAbove) castPositive.le)
        fraction lengthNonnegative
    exact (mul_le_mul_of_nonneg_left
      (switchedTripleCharge_le_three_halves _ _) weightNonnegative).trans
      (mul_le_mul_of_nonneg_right weightBound (by norm_num))
  change (∑ p ∈ selected, _) ≤ _
  calc
    _ ≤ ∑ _p ∈ selected, log (N : ℝ) * ((radius : ℝ) / N) * (3 / 2) := sum_le_sum point
    _ = (selected.card : ℝ) * (log (N : ℝ) * ((radius : ℝ) / N) * (3 / 2)) := by
      simp [nsmul_eq_mul]
    _ ≤ (radius : ℝ) * (log (N : ℝ) * ((radius : ℝ) / N) * (3 / 2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cardBound) (by positivity)
    _ = _ := by ring

#print axioms switchedTripleCharge_le_physical
#print axioms actualSwitchedScore_le_physical_budget
#print axioms switchedSmallComplement_le

end
end UnifiedSievePilot
