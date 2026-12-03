import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

private theorem tail_power_contains_two_terms {total added : ℝ} (totalNonneg : 0 ≤ total)
    (addedNonneg : 0 ≤ added) (degree : ℕ) :
    total ^ (degree + 1) + (degree + 1 : ℝ) * added * total ^ degree ≤
      (total + added) ^ (degree + 1) := by
  induction degree with
  | zero => simp
  | succ degree ih =>
    have multiplied := mul_le_mul_of_nonneg_right ih (add_nonneg totalNonneg addedNonneg)
    calc
      _ ≤ (total ^ (degree + 1) + (degree + 1 : ℝ) * added * total ^ degree) * (total + added) := by
        have residue : 0 ≤ (degree + 1 : ℝ) * added ^ 2 * total ^ degree := by positivity
        simp only [Nat.cast_succ, pow_succ total (degree + 1), pow_succ total degree] at *
        nlinarith only [residue]
      _ ≤ _ := by simpa only [pow_succ _ (degree + 1)] using multiplied

/-- The reciprocal weights of distinct squarefree products at a given rank
are bounded by the factorial term of the exponential generating series. -/
theorem tail_subset_rank_mass_le {α : Type*} [DecidableEq α] (primes : Finset α)
    (weight : α → ℝ) (nonnegative : ∀ p ∈ primes, 0 ≤ weight p) (degree : ℕ) :
    (∑ block ∈ primes.powersetCard degree, ∏ p ∈ block, weight p) ≤
      (∑ p ∈ primes, weight p) ^ degree / degree.factorial := by
  induction primes using Finset.induction_on generalizing degree with
  | empty =>
    cases degree with
    | zero => simp
    | succ degree =>
      rw [powersetCard_eq_empty.mpr (show (∅ : Finset α).card < degree + 1 by simp)]
      simp
  | insert p rest outside ih =>
    cases degree with
    | zero => simp
    | succ degree =>
      let total := ∑ q ∈ rest, weight q
      have totalNonneg : 0 ≤ total := sum_nonneg (fun q member => nonnegative q (mem_insert_of_mem member))
      have weightNonneg : 0 ≤ weight p := nonnegative p (mem_insert_self _ _)
      have restNonneg (q : α) (member : q ∈ rest) : 0 ≤ weight q := nonnegative q (mem_insert_of_mem member)
      have unionDisjoint : Disjoint (rest.powersetCard (degree + 1))
          ((rest.powersetCard degree).image (insert p)) := by
        apply disjoint_left.mpr
        intro block left right
        obtain ⟨child, _, rfl⟩ := mem_image.mp right
        exact outside ((mem_powersetCard.mp left).1 (mem_insert_self _ _))
      have absent (block : Finset α) (member : block ∈ rest.powersetCard degree) : p ∉ block :=
        fun inside => outside ((mem_powersetCard.mp member).1 inside)
      have injective : Set.InjOn (insert p) (↑(rest.powersetCard degree) : Set (Finset α)) := by
        intro a aMember b bMember same
        have erased := congrArg (fun block : Finset α => block.erase p) same
        simpa only [erase_insert (absent a aMember), erase_insert (absent b bMember)] using erased
      rw [powersetCard_succ_insert outside, sum_union unionDisjoint, sum_image injective,
        sum_insert outside]
      have comesFromRest : (∑ block ∈ rest.powersetCard degree, ∏ q ∈ insert p block, weight q) =
          weight p * ∑ block ∈ rest.powersetCard degree, ∏ q ∈ block, weight q := by
        rw [mul_sum]
        exact sum_congr rfl (fun block member => prod_insert (absent block member))
      rw [comesFromRest]
      change _ ≤ (weight p + total) ^ (degree + 1) / ((degree + 1).factorial : ℝ)
      have degreePositive : (0 : ℝ) < degree.factorial := by positivity
      have successorPositive : (0 : ℝ) < (degree + 1).factorial := by positivity
      calc
        _ ≤ total ^ (degree + 1) / ((degree + 1).factorial : ℝ) +
              weight p * (total ^ degree / (degree.factorial : ℝ)) :=
          add_le_add (ih restNonneg (degree + 1))
            (mul_le_mul_of_nonneg_left (ih restNonneg degree) weightNonneg)
        _ = (total ^ (degree + 1) + (degree + 1 : ℝ) * weight p * total ^ degree) /
            ((degree + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp [degreePositive.ne']
        _ ≤ _ := by
          rw [add_comm (weight p) total]
          exact div_le_div_of_nonneg_right (tail_power_contains_two_terms totalNonneg weightNonneg degree)
            successorPositive.le

#print axioms tail_subset_rank_mass_le

/-- Summing even ranks starting at four gives the actual hyperbolic remainder
that controls ordinary words with five or more factors. -/
theorem tail_even_subset_rank_sum_le_cosh {α : Type*} [DecidableEq α] (primes : Finset α)
    (weight : α → ℝ) (nonnegative : ∀ p ∈ primes, 0 ≤ weight p) (ranks : ℕ) :
    (∑ rank ∈ range ranks, ∑ block ∈ primes.powersetCard (2 * (rank + 2)),
      ∏ p ∈ block, weight p) ≤
      cosh (∑ p ∈ primes, weight p) - 1 - (∑ p ∈ primes, weight p) ^ 2 / 2 := by
  let reciprocalSum := ∑ p ∈ primes, weight p
  have positive : 0 ≤ reciprocalSum := sum_nonneg nonnegative
  have series := Real.hasSum_cosh reciprocalSum
  have tail := (hasSum_nat_add_iff' 2).2 series
  have truncation := tail.summable.sum_le_tsum (range ranks) (fun rank _ =>
    show 0 ≤ reciprocalSum ^ (2 * (rank + 2)) / ((2 * (rank + 2)).factorial : ℝ) by positivity)
  rw [tail.tsum_eq] at truncation
  norm_num [sum_range_succ, Nat.factorial] at truncation
  exact (sum_le_sum (fun rank _ => tail_subset_rank_mass_le primes weight nonnegative (2 * (rank + 2)))).trans
    (by convert truncation using 1 <;> ring)

#print axioms tail_even_subset_rank_sum_le_cosh

end UnifiedSievePilot
