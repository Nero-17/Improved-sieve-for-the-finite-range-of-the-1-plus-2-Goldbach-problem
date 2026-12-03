import SprintTailBaseHighRadius
import SprintChordSquare

namespace UnifiedSievePilot

open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

noncomputable section

theorem sprintTailOrdinarySquareRadius_eq {length : ℝ} {mark : ℕ}
    (lengthPositive : 0 < length) (markPositive : 0 < mark) :
    ordinaryMarkedSquareRadius length mark = sprintTailOrdinarySquareRadius length mark := by
  have root : sqrt (mark : ℝ) = exp (log (mark : ℝ) / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (Nat.cast_pos.mpr markPositive)]
    congr 1
    ring
  unfold ordinaryMarkedSquareRadius sprintTailOrdinarySquareRadius
  rw [sqrt_mul lengthPositive.le, root, exp_sub]
  field_simp [(sqrt_pos.mpr lengthPositive).ne', (exp_pos (log (mark : ℝ) / 2)).ne']
  <;> ring

/-- Only the physical prime divisors of the square need to be pruned from
the ordinary column before applying the marked character estimate. -/
def sprintTailOrdinarySquarePruning (radius : ℝ) : Finset ℕ :=
  (range (⌊radius⌋₊ + 1)).filter Nat.Prime

theorem sprintTailOrdinarySquarePruning_card {radius : ℝ} (positive : 0 ≤ radius) :
    ((sprintTailOrdinarySquarePruning radius).card : ℝ) ≤ radius + 1 := by
  have count : (sprintTailOrdinarySquarePruning radius).card ≤ ⌊radius⌋₊ + 1 := by
    simpa [sprintTailOrdinarySquarePruning] using card_filter_le (s := range (⌊radius⌋₊ + 1)) Nat.Prime
  have cast : ((sprintTailOrdinarySquarePruning radius).card : ℝ) ≤ (⌊radius⌋₊ : ℝ) + 1 := by
    exact_mod_cast count
  exact cast.trans (add_le_add_left (Nat.floor_le positive) 1)

theorem sprintOrdinary_primePowerChain_mass {N p : ℕ} (positive : 0 < N) (prime : p.Prime)
    (inputs : Finset ℕ) (below : ∀ n ∈ inputs, n ≤ N) :
    (∑ n ∈ inputs.filter (fun n => p ∣ n), ordinaryMangoldtWeight N n) ≤ log (N : ℝ) / 4 := by
  let dropped := inputs.filter (fun n => p ∣ n)
  have point (n : ℕ) : ordinaryMangoldtWeight N n ≤ Λ n / 4 := by
    unfold ordinaryMangoldtWeight
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show (n : ℝ) / N * (1 - (n : ℝ) / N) ≤ 1 / 4 by
      nlinarith only [sq_nonneg ((n : ℝ) / N - 1 / 2)]) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
  have reduced : (∑ n ∈ dropped.filter IsPrimePow, Λ n) = ∑ n ∈ dropped, Λ n := by
    apply sum_subset (filter_subset ..)
    intro n belongs excluded
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun power => excluded (mem_filter.mpr ⟨belongs,power⟩))
  have subset : dropped.filter IsPrimePow ⊆ (p ^ Nat.log p N).divisors := by
    intro n member
    obtain ⟨droppedMember, isPower⟩ := mem_filter.mp member
    obtain ⟨input, divides⟩ := mem_filter.mp droppedMember
    obtain ⟨q, k, qPrime, _, rfl⟩ := (isPrimePow_nat_iff n).mp isPower
    have equal := (Nat.prime_dvd_prime_iff_eq prime qPrime).mp (prime.dvd_of_dvd_pow divides)
    subst q
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le prime.one_lt (below _ input)),
      pow_ne_zero _ prime.ne_zero⟩
  have logCompare := log_le_log (Nat.cast_pos.mpr (pow_pos prime.pos (Nat.log p N)))
    (show ((p ^ Nat.log p N : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.pow_log_le_self p positive.ne')
  calc
    _ ≤ (∑ n ∈ dropped, Λ n) / 4 := by rw [sum_div]; exact sum_le_sum fun n _ => point n
    _ = (∑ n ∈ dropped.filter IsPrimePow, Λ n) / 4 := by rw [reduced]
    _ ≤ _ := div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg subset
      (f := fun n : ℕ => Λ n) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
        (ArithmeticFunction.vonMangoldt_sum.trans_le logCompare)) (by norm_num)

/-- Replacing an arbitrary physical pruning by a larger marked pruning
costs only the Mangoldt mass of the additional prime power chains. -/
theorem sprintTailOrdinaryMarkedColumn_pruning {N q : ℕ} (positive : 0 < N)
    (bases extra : Finset ℕ) (extraPrime : ∀ p ∈ extra, p.Prime) :
    ordinaryPrunedSievedColumn N q bases ≤ ordinaryPrunedSievedColumn N q (bases ∪ extra) +
      (extra.card : ℝ) * (log (N : ℝ) / 4) := by
  let source := ((ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n)).filter
    (fun n => q ∣ N - n)
  let keep (n : ℕ) := ∀ p ∈ extra, ¬p ∣ n
  let erased := source.filter fun n => ¬keep n
  have expanded : source.filter keep =
      ((ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases ∪ extra, ¬p ∣ n)).filter
        (fun n => q ∣ N - n) := by
    ext n
    simp only [source, keep, mem_filter, mem_union, or_imp, forall_and]
    tauto
  have inside (n : ℕ) (member : n ∈ erased) : n < N :=
    mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp member).1).1).1).1
  have point (n : ℕ) (member : n ∈ erased) :
      ordinaryMangoldtWeight N n ≤ ∑ p ∈ extra, if p ∣ n then ordinaryMangoldtWeight N n else 0 := by
    have excluded := (mem_filter.mp member).2
    change ¬(∀ p ∈ extra, ¬ p ∣ n) at excluded
    push Not at excluded
    obtain ⟨p, chosen, divides⟩ := excluded
    have nonnegative := ordinaryMangoldtWeight_nonneg (inside n member)
    simpa only [ite_eq_left divides] using (single_le_sum (s := extra)
      (f := fun p => if p ∣ n then ordinaryMangoldtWeight N n else 0)
      (fun p _ => by split <;> positivity) chosen)
  have bill : (∑ n ∈ erased, ordinaryMangoldtWeight N n) ≤ (extra.card : ℝ) * (log (N : ℝ) / 4) := by
    refine (sum_le_sum point).trans ?_
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ extra, log (N : ℝ) / 4 := by
        apply sum_le_sum
        intro p belongs
        rw [← sum_filter]
        exact sprintOrdinary_primePowerChain_mass positive (extraPrime p belongs) erased (fun n hn => (inside n hn).le)
      _ = _ := by simp
  unfold ordinaryPrunedSievedColumn
  rw [← expanded]
  change (∑ n ∈ source, ordinaryMangoldtWeight N n) ≤
    (∑ n ∈ source.filter keep, ordinaryMangoldtWeight N n) + _
  have totals := sum_filter_add_sum_filter_not source keep (fun n => ordinaryMangoldtWeight N n)
  rw [← totals]
  exact add_le_add_right bill _

#print axioms sprintTailOrdinarySquareRadius_eq
#print axioms sprintTailOrdinaryMarkedColumn_pruning

end

end UnifiedSievePilot
