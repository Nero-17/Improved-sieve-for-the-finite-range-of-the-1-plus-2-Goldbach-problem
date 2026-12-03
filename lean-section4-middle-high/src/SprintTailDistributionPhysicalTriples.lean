import SprintTailDistributionLargeActual
import SprintTailDistributionMarkedFiberCubic
import SprintTailDistributionSmallRanks

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def tailDistributionRootTriples (N last : ℕ) (sample : ℕ → ℝ) : Finset (List ℕ) :=
  (tailDistributionPreviousFiber N 1 last sample).filter fun earlier => earlier.length = 3

def tailDistributionMarkedTriples (N last : ℕ) (sample : ℕ → ℝ) : Finset (ℕ × List ℕ) :=
  (tailDistributionMarkedFiber N last sample).filter fun entry => entry.2.length = 2

theorem tailDistributionRootTriple_count [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    ((tailDistributionRootTriples N last sample).card : ℝ) ≤ exp (3 * (3 / 32) * log (N : ℝ)) := by
  let length := log (N : ℝ)
  let z := exp ((3 / 32) * length)
  let predecessors := tailDistributionPredecessors length last
  let family := tailDistributionRootTriples N last sample
  have support (earlier : List ℕ) (member : earlier ∈ family) : earlier.toFinset ⊆ predecessors :=
    (tailDistributionPreviousFiber_support (mark := 1) tail (by decide) sample unit (mem_filter.mp member).1).2.1
  have count := tail_unmarked_triples_count predecessors family (fun _ hp => (mem_filter.mp hp).2) support
  have subset : predecessors ⊆ Icc 1 ⌊z⌋₊ := by
    intro p hp
    obtain ⟨boundary, _, prime⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨prime.one_le, Nat.lt_succ_iff.mp (mem_range.mp boundary)⟩
  have predCount := card_le_card subset
  rw [Nat.card_Icc] at predCount
  simp at predCount
  have realCount : (predecessors.card : ℝ) ≤ z :=
    (Nat.cast_le.mpr predCount).trans (Nat.floor_le (exp_pos _).le)
  have power := pow_le_pow_left₀ (Nat.cast_nonneg _) realCount 3
  have realTriple : (family.card : ℝ) ≤ (predecessors.card : ℝ)^3 := by exact_mod_cast count
  refine realTriple.trans (power.trans_eq ?_)
  unfold z length
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tailDistributionMarkedTriple_count [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (lastLower : 11 ≤ last) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    ((tailDistributionMarkedTriples N last sample).card : ℝ) ≤
      1.058 * exp (((19 / 40) / 0.9986) * log (N : ℝ) -
        ((((19 / 40) / 0.9986) - 21 / 80) / 3) * log (N : ℝ)) *
          (1 / ((21 / 80) * log (N : ℝ)) + 2 / ((3 / 32) * log (N : ℝ))) := by
  let length := log (N : ℝ)
  let effective : ℝ := (19 / 40) / 0.9986
  let w := ((effective - 21 / 80) / 3) * length
  let z := exp ((3 / 32) * length)
  let d := exp ((21 / 80) * length)
  let height := exp (effective * length)
  let family := tailDistributionMarkedTriples N last sample
  let marks := ordinaryPrunedLowMarkIndices N
  let primes := tailDistributionPredecessors length last
  have entryFacts (entry : ℕ × List ℕ) (hp : entry ∈ family) :
      entry.1 ∈ marks ∧ entry.2 ∈ tailDistributionPreviousFiber N entry.1 last sample := by
    cases entry
    exact tailDistributionMarkedFiber_mem.mp (mem_filter.mp hp).1
  have previous (entry : ℕ × List ℕ) (hp : entry ∈ family) :=
    tailDistributionPreviousFiber_support tail
      (tail_distribution_lowMark_support (entryFacts entry hp).1).1.pos sample unit (entryFacts entry hp).2
  have transported := tail_marked_triples_transport primes marks family (height := height)
    (fun entry hp => (entryFacts entry hp).1) (fun _ hp => (mem_filter.mp hp).2)
    (fun entry hp => (previous entry hp).2.1)
    (fun entry hp => (pairwise_sort _ (· ≥ ·)).sublist
      ((ordinaryPhysicalDivisors_iff_sublist _ _).mp (previous entry hp).1))
    (fun entry hp => by
      cases entry with
      | mk mark earlier =>
        have nonempty : earlier ≠ [] := by
          have degree := (mem_filter.mp hp).2
          intro zero
          simp [zero] at degree
        exact (tailDistributionMarkedFiber_firstCubic tail lastLower sample unit nonempty (mem_filter.mp hp).1).le)
  have lengthPositive : 0 < length := by change 0 < log (N : ℝ); linarith only [tail]
  have wLower : 1 ≤ w := by unfold w effective length; linarith only [tail]
  have yLarge : 2 ≤ exp w := by linarith only [wLower, add_one_le_exp w]
  have zLarge := tailDistributionAfterHead_cutoffLarge tail
  have zLog : 105 / 4 ≤ log z := by unfold z length; rw [log_exp]; linarith only [tail]
  have dLog : 105 / 4 ≤ log d := by unfold d length; rw [log_exp]; linarith only [tail]
  have dLarge : 14938 ≤ d := zLarge.trans
    (exp_le_exp.mpr (by linarith only [lengthPositive.le]))
  have rectangle := tail_marked_triples_card_le primes marks (height := height) (switch := exp w)
    (exteriorCutoff := z) (markCap := d) (exp_pos _).le yLarge zLarge zLog dLarge dLog
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.2.pos) (fun q hq => tail_distribution_lowMark_support hq)
  refine (Nat.cast_le.mpr transported).trans (rectangle.trans_eq ?_)
  unfold d z height
  rw [log_exp, log_exp]
  have first : (exp w)^2 * exp ((21 / 80) * length) = exp (effective * length - w) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    unfold w
    push_cast
    ring
  have second : exp (effective * length) / exp w = exp (effective * length - w) :=
    (exp_sub _ _).symm
  calc
    _ = 1.058 * ((exp w)^2 * exp ((21 / 80) * length)) / ((21 / 80) * length) +
        2 * 1.058 * (exp (effective * length) / exp w) / ((3 / 32) * length) := by ring
    _ = _ := by rw [first, second]; unfold w effective length; ring

#print axioms tailDistributionRootTriple_count
#print axioms tailDistributionMarkedTriple_count

end
end UnifiedSievePilot
