import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

noncomputable section

def tailOddProducts (primes : Finset ℕ) (cutoff : ℝ) (minPairs : ℕ := 2) : Finset (Finset ℕ) :=
  primes.powerset.filter fun block => 2 * minPairs + 1 ≤ block.card ∧ block.card % 2 = 1 ∧
    (∏ p ∈ block, (p : ℝ)) ≤ cutoff

def tailEvenProducts (primes : Finset ℕ) (minPairs : ℕ := 2) : Finset (Finset ℕ) :=
  primes.powerset.filter fun block => 2 * minPairs ≤ block.card ∧ block.card % 2 = 0

/-- Charge each log factor of an accepted odd product to its even residual
after erasing that prime. The pairing uses the actual squarefree products. -/
theorem tail_odd_product_log_sum_upper (primes : Finset ℕ) {cutoff constant : ℝ} {minPairs : ℕ}
    (primesPositive : ∀ p ∈ primes, 1 ≤ p) (cutoffNonnegative : 0 ≤ cutoff)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ constant * threshold) :
    (∑ block ∈ tailOddProducts primes cutoff minPairs, log (∏ p ∈ block, (p : ℝ))) ≤
      constant * cutoff * (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) := by
  classical
  let source := (tailOddProducts primes cutoff minPairs).sigma (fun b => b)
  let candidates := fun b : Finset ℕ => primes.filter (fun p : ℕ => (p : ℝ) ≤ cutoff / (∏ q ∈ b, (q : ℝ)))
  let target := (tailEvenProducts primes minPairs).sigma candidates
  let remove : (Σ _ : Finset ℕ, ℕ) → (Σ _ : Finset ℕ, ℕ) := fun tag =>
    ⟨tag.1.erase tag.2, tag.2⟩
  have follows : source.image remove ⊆ target := by
    intro tagged taggedMember
    obtain ⟨⟨block, p⟩, sourceMember, rfl⟩ := mem_image.mp taggedMember
    obtain ⟨blockMember, inBlock⟩ := mem_sigma.mp sourceMember
    obtain ⟨subset, rank, odd, product⟩ := mem_filter.mp blockMember
    have bounded : block ⊆ primes := mem_powerset.mp subset
    have erasedSubset : block.erase p ⊆ primes := (erase_subset _ _).trans bounded
    have cardinal := card_erase_of_mem inBlock
    have erasedPositive : 0 < ∏ q ∈ block.erase p, (q : ℝ) :=
      prod_pos (fun q mem => by exact_mod_cast Nat.succ_le_iff.mp (primesPositive q (erasedSubset mem)))
    apply mem_sigma.mpr
    constructor
    · have size : (block.erase p).card = block.card - 1 := cardinal
      have oldRank : 2 * minPairs + 1 ≤ block.card := rank
      have oldParity : block.card % 2 = 1 := odd
      change block.erase p ∈ tailEvenProducts primes minPairs
      exact mem_filter.mpr ⟨mem_powerset.mpr erasedSubset, by omega, by omega⟩
    · apply mem_filter.mpr
      refine ⟨bounded inBlock, (le_div_iff₀ erasedPositive).mpr ?_⟩
      rw [← prod_insert (notMem_erase _ _), insert_erase inBlock]
      exact product
  have injective : Set.InjOn remove (source : Set (Σ _ : Finset ℕ, ℕ)) := by
    rintro ⟨block, p⟩ sourceMember ⟨otherBlock, q⟩ otherMember same
    have samePrime : p = q := congrArg (fun tagged : Σ _ : Finset ℕ, ℕ => tagged.2) same
    subst q
    have sameResidual : block.erase p = otherBlock.erase p := congrArg Sigma.fst same
    have identical : block = otherBlock := by
      calc
        block = insert p (block.erase p) := (insert_erase (mem_sigma.mp sourceMember).2).symm
        _ = insert p (otherBlock.erase p) := congrArg (insert p) sameResidual
        _ = otherBlock := insert_erase (mem_sigma.mp otherMember).2
    subst otherBlock
    rfl
  have taggedSums : (∑ tag ∈ source, log (tag.2 : ℝ)) ≤ ∑ tag ∈ target, log (tag.2 : ℝ) :=
    sum_le_sum_of_injOn remove injective follows (fun _ _ => le_rfl) (fun tag member _ =>
      log_nonneg (by exact_mod_cast primesPositive tag.2 (mem_filter.mp (mem_sigma.mp member).2).1))
  calc
    _ = ∑ tag ∈ source, log (tag.2 : ℝ) := by
      unfold source
      rw [sum_sigma]
      apply sum_congr rfl
      intro block member
      exact log_prod (fun p inside => by
        exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp
          (primesPositive p ((mem_powerset.mp (mem_filter.mp member).1) inside)))))
    _ ≤ ∑ tag ∈ target, log (tag.2 : ℝ) := taggedSums
    _ ≤ _ := by
      unfold target
      rw [sum_sigma, mul_sum]
      apply sum_le_sum
      intro block member
      unfold candidates
      have denominatorNonneg : 0 ≤ ∏ q ∈ block, (q : ℝ) :=
        prod_nonneg (fun q _ => Nat.cast_nonneg q)
      exact (theta _ (div_nonneg cutoffNonnegative denominatorNonneg)).trans_eq (by ring)

#print axioms tail_odd_product_log_sum_upper

end
end UnifiedSievePilot
