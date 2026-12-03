import SprintCentralOrdinaryTripleFiber
import SprintCentralOrdinaryTriplePairs
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

open private tail_physical_word_order tail_physical_word_key from SprintTailDistributionRankTransport
open private centralOrdinary_orderedPairs_card from SprintCentralOrdinaryTriplePairs

noncomputable section

/-- The actual rank-three root prefixes inject into three-element subsets. -/
theorem centralOrdinary_rootTriple_factorial_count {N last : ℕ} (sample : ℕ → ℝ) :
    let predecessors := tailDistributionPredecessors (log (N : ℝ)) last
    ((tailDistributionRootTriples N last sample).card : ℝ) ≤ (predecessors.card : ℝ)^3 / 6 := by
  intro predecessors
  let words := tailDistributionRootTriples N last sample
  have support (word : List ℕ) (member : word ∈ words) :=
    centralOrdinary_physicalFiber_structure (mem_filter.mp member).1
  have included : words.image List.toFinset ⊆ predecessors.powersetCard 3 := by
    intro block member
    obtain ⟨word, wordMember, rfl⟩ := mem_image.mp member
    have physical := (support word wordMember).2.1
    have size := List.toFinset_card_of_nodup (tail_physical_word_order physical).1
    exact mem_powersetCard.mpr ⟨(support word wordMember).2.2.1,
      size.trans (mem_filter.mp wordMember).2⟩
  have injective : Set.InjOn List.toFinset (words : Set (List ℕ)) := by
    intro first firstMember second secondMember equal
    exact tail_physical_word_key (support first firstMember).2.1
      (support second secondMember).2.1 equal
  have cardBound := card_le_card included
  rw [card_image_of_injOn injective] at cardBound
  have factorial := tail_subset_rank_mass_le predecessors (fun _ => 1) (fun _ _ => zero_le_one) 3
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at factorial
  norm_num [Nat.factorial] at factorial
  exact (Nat.cast_le.mpr cardBound).trans (by simpa only [card_powersetCard] using factorial)

/-- Each small exterior marked triple contributes one ordered predecessor
pair and one prime below the exterior endpoint. -/
theorem centralOrdinary_smallMarkedTriple_pair_count {N last : ℕ}
    (sample : ℕ → ℝ) (threshold : ℝ) :
    let predecessors := tailDistributionPredecessors (log (N : ℝ)) last
    (((tailDistributionMarkedTriples N last sample).filter
      (fun entry => (entry.1 : ℝ) ≤ threshold)).card : ℝ) ≤
        (predecessors.card : ℝ)^2 / 2 * (((Icc 0 ⌊threshold⌋₊).filter Nat.Prime).card : ℝ) := by
  intro predecessors
  let marks := (Icc 0 ⌊threshold⌋₊).filter Nat.Prime
  let column (larger smaller : ℕ) : Finset ℕ :=
    (ordinaryPrunedLowMarkIndices N).filter fun mark : ℕ => (mark : ℝ) ≤ threshold ∧
      ordinaryRosserPasses .upper (ordinaryPhysicalLabel (log (N : ℝ)) sample)
        (ordinaryMarkedLevel (log (N : ℝ)) mark) [larger, smaller, last]
  have columnCount (larger smaller : ℕ) : (column larger smaller).card ≤ marks.card := by
    apply card_le_card
    intro q member
    have physical := (mem_filter.mp member).1
    have prime := (tail_distribution_lowMark_support physical).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (mem_filter.mp member).2.1⟩, prime⟩
  have pairs := centralOrdinary_orderedPairs_card predecessors
  rw [card_sigma, Nat.cast_sum] at pairs
  calc
    _ ≤ ∑ larger ∈ predecessors, ∑ smaller ∈ predecessors.filter (· < larger),
        ((column larger smaller).card : ℝ) :=
      centralOrdinary_markedTriple_filter_of_columns sample (fun mark => (mark : ℝ) ≤ threshold)
    _ ≤ ∑ larger ∈ predecessors, ∑ smaller ∈ predecessors.filter (· < larger), (marks.card : ℝ) :=
      sum_le_sum fun larger _ => sum_le_sum fun smaller _ => Nat.cast_le.mpr (columnCount larger smaller)
    _ = (∑ larger ∈ predecessors, ((predecessors.filter (· < larger)).card : ℝ)) * marks.card := by
      simp only [sum_const, nsmul_eq_mul, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right pairs (Nat.cast_nonneg _)

private theorem centralOrdinary_elementary_cutoff_large {length : ℝ} (lower : 108 ≤ length) :
    2000 ≤ exp ((3 / 32) * length) := by
  have base : (8 / 3 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  calc
    _ ≤ (8 / 3 : ℝ)^10 := by norm_num
    _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) base 10
    _ = exp 10 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr (by linarith only [lower])

private theorem centralOrdinary_elementary_predecessor_pi [GeneralizedRiemannHypothesis]
    {length : ℝ} (lower : 108 ≤ length) (last : ℕ) :
    ((tailDistributionPredecessors length last).card : ℝ) ≤
      exp ((3 / 32) * length) * centralOrdinaryPrimeEnvelope ((3 / 32) * length) := by
  let endpoint := exp ((3 / 32) * length)
  have subset : tailDistributionPredecessors length last ⊆ (Icc 0 ⌊endpoint⌋₊).filter Nat.Prime := by
    intro p member
    obtain ⟨boundary, _, prime⟩ := mem_filter.mp (mem_filter.mp member).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (mem_range.mp boundary)⟩, prime⟩
  have large : 2000 ≤ endpoint := centralOrdinary_elementary_cutoff_large lower
  refine (Nat.cast_le.mpr (card_le_card subset)).trans ((centralOrdinary_primeCount_from2000 large).trans_eq ?_)
  unfold endpoint centralOrdinaryPrimeEnvelope
  rw [log_exp]
  ring

/-- The two elementary terms use the original physical populations, with
the tested cutoff left arbitrary so it can retain the actual final draw. -/
theorem centralOrdinary_late_elementary_at_cutoff [GeneralizedRiemannHypothesis]
    {N last : ℕ} (lower : 108 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (charge testedCutoff : ℝ)
    (cutoffBound : exp (((19 / 40) / 0.998529) * log (N : ℝ) - charge) ≤ testedCutoff)
    (exteriorBound : (3 / 32) * log (N : ℝ) ≤
      (((19 / 40) / 0.998529) - 2 * (3 / 32)) * log (N : ℝ) - charge - 4) :
    let length := log (N : ℝ)
    let exterior := (((19 / 40) / 0.998529) - 2 * (3 / 32)) * length - charge - 4
    let short := centralOrdinaryPrimeEnvelope ((3 / 32) * length)
    ((tailDistributionRootTriples N last sample).card : ℝ) +
      ((tailDistributionMarkedTriples N last sample).filter
        (fun entry => (entry.1 : ℝ) ≤ exp exterior)).card / 2 ≤
      testedCutoff * (exp ((3 * (3 / 32) - ((19 / 40) / 0.998529)) * length + charge) * short^3 / 6 +
        exp (-4) * centralOrdinaryPrimeEnvelope exterior * short^2 / 4) := by
  intro length exterior short
  let shortWidth := (3 / 32 : ℝ) * length
  have widthPositive : 0 < shortWidth := by dsimp [shortWidth, length]; linarith
  have exteriorPositive : 0 < exterior := widthPositive.trans_le exteriorBound
  have shortNonnegative : 0 ≤ short := by
    change 0 ≤ centralOrdinaryPrimeEnvelope shortWidth
    unfold centralOrdinaryPrimeEnvelope
    positivity
  have exteriorNonnegative : 0 ≤ centralOrdinaryPrimeEnvelope exterior := by
    unfold centralOrdinaryPrimeEnvelope
    positivity
  have predecessor := centralOrdinary_elementary_predecessor_pi lower last
  have lowerExterior : 2000 ≤ exp exterior := calc
    _ ≤ exp shortWidth := centralOrdinary_elementary_cutoff_large lower
    _ ≤ _ := exp_le_exp.mpr exteriorBound
  have markCount := centralOrdinary_primeCount_from2000 lowerExterior
  rw [log_exp] at markCount
  have markCountReady :
      (((Icc 0 ⌊exp exterior⌋₊).filter Nat.Prime).card : ℝ) ≤
        exp exterior * centralOrdinaryPrimeEnvelope exterior :=
    markCount.trans_eq (by unfold centralOrdinaryPrimeEnvelope; ring)
  have root := (centralOrdinary_rootTriple_factorial_count (N := N) (last := last) sample).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) predecessor 3) (by norm_num))
  have marked := (centralOrdinary_smallMarkedTriple_pair_count (N := N) (last := last) sample (exp exterior)).trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) predecessor 2) (by norm_num))
      markCountReady (Nat.cast_nonneg _) (by positivity))
  refine (add_le_add root (div_le_div_of_nonneg_right marked (by norm_num))).trans ?_
  have rootExp : exp shortWidth ^ 3 =
      exp (((19 / 40) / 0.998529) * length - charge) *
        exp ((3 * (3 / 32) - ((19 / 40) / 0.998529)) * length + charge) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    unfold shortWidth
    push_cast
    ring
  have markExp : exp shortWidth ^ 2 * exp exterior =
      exp (((19 / 40) / 0.998529) * length - charge) * exp (-4) := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    unfold shortWidth exterior
    push_cast
    ring
  change (exp shortWidth * short)^3 / 6 +
    ((exp shortWidth * short)^2 / 2 * (exp exterior * centralOrdinaryPrimeEnvelope exterior)) / 2 ≤ _
  simp only [mul_pow]
  calc
    _ = exp (((19 / 40) / 0.998529) * length - charge) *
        (exp ((3 * (3 / 32) - ((19 / 40) / 0.998529)) * length + charge) * short^3 / 6 +
          exp (-4) * centralOrdinaryPrimeEnvelope exterior * short^2 / 4) := by
      rw [rootExp]
      rw [show exp shortWidth ^ 2 * short ^ 2 / 2 *
          (exp exterior * centralOrdinaryPrimeEnvelope exterior) / 2 =
          (exp shortWidth ^ 2 * exp exterior) * (centralOrdinaryPrimeEnvelope exterior * short^2 / 4) by ring,
        markExp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cutoffBound (by positivity)

#print axioms centralOrdinary_rootTriple_factorial_count
#print axioms centralOrdinary_smallMarkedTriple_pair_count
#print axioms centralOrdinary_late_elementary_at_cutoff

end
end UnifiedSievePilot
