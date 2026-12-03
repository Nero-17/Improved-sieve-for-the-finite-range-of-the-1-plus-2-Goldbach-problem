import SprintOrdinaryAPPrice
import SprintOrdinaryAPErrorSum

namespace UnifiedSievePilot

open ChenSections Finset Real
open scoped Classical

noncomputable section

private theorem centralOrdinaryHead_product_bounds {N : ℕ} {subset : Finset ℕ}
    (present : subset ∈ (ordinaryActiveHead N).powerset) :
    0 < (∏ p ∈ subset, p) ∧ (∏ p ∈ subset, p) ≤ 105 := by
  have contained := mem_powerset.mp present
  have subsetHead : subset ⊆ ordinaryHeadPrimes := contained.trans (filter_subset _ _)
  have positive : (0 : ℕ) < ∏ p ∈ subset, p :=
    Finset.prod_pos fun p member => (ordinaryActiveHead_prime (contained member)).pos
  have full : (∏ p ∈ ordinaryHeadPrimes, p) = 105 := by
    norm_num [ordinaryHeadPrimes, prod_insert]
  have divides : (∏ p ∈ subset, p) ∣ 105 := by
    rw [← full]
    exact Finset.prod_dvd_prod_of_subset _ _ _ subsetHead
  exact ⟨positive, Nat.le_of_dvd (by norm_num) divides⟩

private theorem centralOrdinaryHead_log_le {N : ℕ} {subset : Finset ℕ}
    (present : subset ∈ (ordinaryActiveHead N).powerset) :
    log ((∏ p ∈ subset, p : ℕ) : ℝ) ≤ 5 := by
  obtain ⟨positive, upper⟩ := centralOrdinaryHead_product_bounds present
  have expLower : (8 / 3 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr positive)).2
  calc
    _ ≤ (105 : ℝ) := by exact_mod_cast upper
    _ ≤ (8 / 3 : ℝ)^5 := by norm_num
    _ ≤ (exp 1)^5 := pow_le_pow_left₀ (by norm_num) expLower 5
    _ = _ := by rw [← exp_nat_mul]; norm_num

/-- Genuine GRH AP prices summed over the actual positive-probability
Rosser words and the active ordinary head. The remaining support input
is a bound on the actual exterior-mark times word product. -/
theorem centralOrdinaryRosserAPError_le_GRH [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (bases coordinates : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime)
    (basesCount : bases.card ≤ 25001) (parity : OrdinaryParity) (level : ℝ)
    (supportPrice : ∀ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
      0 < ordinaryWordProbability coordinates parity (log (N : ℝ)) level word →
        log ((mark * word.prod : ℕ) : ℝ) ≤ (27 / 50) * log (N : ℝ)) :
    |ordinaryRosserAPError N mark bases coordinates parity level| ≤
      ∑ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
        ordinaryWordProbability coordinates parity (log (N : ℝ)) level word *
          ∑ subset ∈ (ordinaryActiveHead N).powerset,
            sqrt (N : ℝ) * ((50 / 193) * log ((mark * word.prod * ∏ p ∈ subset, p : ℕ) : ℝ) +
              (3 / 5) / ((mark * word.prod * ∏ p ∈ subset, p).totient : ℝ)) := by
  apply ordinaryRosserAPError_le_of_raw_prices
  intro word member probability subset present
  let modulus := mark * word.prod * ∏ p ∈ subset, p
  have wordPositive := List.prod_pos (fun p hp => (ordinaryPhysicalDivisors_prime member hp).2.pos)
  have headPositive := (centralOrdinaryHead_product_bounds present).1
  have modulusPositive : 0 < modulus := Nat.mul_pos (Nat.mul_pos markPositive wordPositive) headPositive
  let _ : NeZero modulus := ⟨modulusPositive.ne'⟩
  have modulusLog : log (modulus : ℝ) ≤ (3 / 5) * log (N : ℝ) := by
    unfold modulus
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (Nat.mul_pos markPositive wordPositive).ne')
      (Nat.cast_ne_zero.mpr headPositive.ne')]
    linarith only [supportPrice word member probability, centralOrdinaryHead_log_le present, lengthLower]
  change |ordinaryPrunedAPError N modulus bases| ≤ _
  by_cases coprime : N.Coprime modulus
  · exact ordinaryPrunedAPError_le_log_of_GRH bases primeBases basesCount lengthLower modulusLog coprime
  rw [ordinaryPrunedAPError_zero_of_not_coprime coprime, abs_zero]
  exact mul_nonneg (sqrt_nonneg _) (add_nonneg
    (mul_nonneg (by norm_num) (log_natCast_nonneg modulus)) (by positivity))

#print axioms centralOrdinaryRosserAPError_le_GRH

end
end UnifiedSievePilot
