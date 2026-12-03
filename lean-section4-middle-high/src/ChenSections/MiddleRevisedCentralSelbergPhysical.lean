import ChenSections.MiddleRevisedCentralSelbergProjection

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The physical Selberg level used for the switched sieve above 90. -/
def upperSwitchSelbergLevel (length : ℝ) : ℝ :=
  exp ((19 / 80) * length - 4)

/-- The first possible short prime before the principal support is widened. -/
def upperSwitchSelbergShortCutoff (length : ℝ) : ℝ :=
  exp ((3 / 32) * length - 1 / 80)

theorem upperSwitchSelbergLevel_ge_seven {length : ℝ} (lengthLower : 90 ≤ length) :
    7 ≤ upperSwitchSelbergLevel length := by
  unfold upperSwitchSelbergLevel
  linarith only [add_one_le_exp ((19 / 80) * length - 4), lengthLower]

theorem upperSwitchSelbergShortCutoff_gt_seven {length : ℝ} (lengthLower : 90 ≤ length) :
    7 < upperSwitchSelbergShortCutoff length := by
  unfold upperSwitchSelbergShortCutoff
  linarith only [add_one_le_exp ((3 / 32) * length - 1 / 80), lengthLower]

/-- The Selberg polynomial is zero on nonunits. On units its exceptional
residue is the class of `N`, written using divisibility of the complement. -/
def upperSwitchSelbergB (N m p : ℕ) : ℝ :=
  if p ∣ m then 0 else 1 - ((p : ℝ) - 1) * (if p ∣ N - m then 1 else 0)

theorem upperSwitchSelbergB_eq_unit (N m p : ℕ) (productUpper : m ≤ N) :
    upperSwitchSelbergB N m p =
      if p ∣ m then 0 else upperSwitchSelbergUnitB p (N % p) (m % p) := by
  have residue : m % p = N % p ↔ p ∣ N - m := Nat.modEq_iff_dvd' productUpper
  simp only [upperSwitchSelbergB, upperSwitchSelbergUnitB, residue]

/-- The exact indicator for the retained head primes. -/
def upperSwitchSelbergHeadIndicator (N m : ℕ) : ℝ :=
  ∏ p ∈ upperSwitchSelbergHeadPrimes.filter (fun p => ¬ p ∣ N),
    if p ∣ N - m then 0 else 1

private def upperSwitchSelbergLinearSum (N : ℕ) (level : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ upperSwitchSelbergIndices N level,
    upperSwitchSelbergWeight d * ∏ p ∈ d.primeFactors, upperSwitchSelbergB N m p

/-- The exact square in the physical switched sum, before the head indicator. -/
def upperSwitchSelbergSquare (N : ℕ) (level : ℝ) (m : ℕ) : ℝ :=
  (upperSwitchSelbergLinearSum N level m / upperSwitchSelbergDenominator N level) ^ 2

/-- The physical square expands into pairs of indices with a local factor
at every prime of the union of their supports. -/
theorem upperSwitchSelbergSquare_eq_pairSum (N m : ℕ) (level : ℝ) :
    upperSwitchSelbergSquare N level m =
      (∑ d ∈ upperSwitchSelbergIndices N level, ∑ e ∈ upperSwitchSelbergIndices N level,
        upperSwitchSelbergWeight d * upperSwitchSelbergWeight e *
          ∏ p ∈ d.primeFactors ∪ e.primeFactors,
            (if p ∈ d.primeFactors then upperSwitchSelbergB N m p else 1) *
            (if p ∈ e.primeFactors then upperSwitchSelbergB N m p else 1)) /
        upperSwitchSelbergDenominator N level ^ 2 := by
  unfold upperSwitchSelbergSquare upperSwitchSelbergLinearSum
  rw [div_pow]
  congr 1
  rw [pow_two, sum_mul]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  have first : ((d.primeFactors ∪ e.primeFactors).filter (· ∈ d.primeFactors)) =
      d.primeFactors := by
    ext p
    simp only [mem_filter, mem_union]
    tauto
  have second : ((d.primeFactors ∪ e.primeFactors).filter (· ∈ e.primeFactors)) =
      e.primeFactors := by
    ext p
    simp only [mem_filter, mem_union]
    tauto
  rw [prod_mul_distrib, ← prod_filter, first, ← prod_filter, second]
  ring

private theorem prime_not_dvd_of_lt {p n : ℕ} (prime : p.Prime) (otherPrime : n.Prime)
    (below : (p : ℝ) < n) : ¬ p ∣ n := by
  intro divides
  rcases (Nat.dvd_prime otherPrime).mp divides with one | equal
  · exact prime.ne_one one
  · simp [equal] at below

private theorem selbergProduct_eq_of_large_complement {N short first second d : ℕ} {level : ℝ}
    (shortPrime : short.Prime) (firstPrime : first.Prime) (secondPrime : second.Prime)
    (complementPrime : (N - short * first * second).Prime)
    (complementLarge : level < ((N - short * first * second : ℕ) : ℝ))
    (firstLarge : level < (first : ℝ)) (secondLarge : level < (second : ℝ))
    (index : d ∈ upperSwitchSelbergIndices N level) :
    (∏ p ∈ d.primeFactors, upperSwitchSelbergB N (short * first * second) p) =
      if short ∣ d then 0 else 1 := by
  by_cases shortDivides : short ∣ d
  · rw [ite_eq_left shortDivides]
    have dNonzero := (mem_upperSwitchSelbergIndices.mp index).2.2.1.ne_zero
    have member := Nat.mem_primeFactors.mpr ⟨shortPrime, shortDivides, dNonzero⟩
    have dividesProduct : short ∣ short * first * second :=
      dvd_mul_of_dvd_left (dvd_mul_right short first) second
    exact prod_eq_zero member (ite_eq_left dividesProduct)
  · rw [ite_eq_right shortDivides]
    apply prod_eq_one
    intro p member
    obtain ⟨prime, _, _, lower⟩ := upperSwitchSelbergIndex_primeFacts index member
    have notFirst := prime_not_dvd_of_lt prime firstPrime (lower.trans_lt firstLarge)
    have notSecond := prime_not_dvd_of_lt prime secondPrime (lower.trans_lt secondLarge)
    have notShort : ¬ p ∣ short := by
      intro divides
      rcases (Nat.dvd_prime shortPrime).mp divides with one | equal
      · exact prime.ne_one one
      · exact shortDivides (equal ▸ Nat.dvd_of_mem_primeFactors member)
    have notProduct : ¬ p ∣ short * first * second := by
      intro divides
      rcases prime.dvd_mul.mp divides with firstTwo | last
      · exact (prime.dvd_mul.mp firstTwo).elim notShort notFirst
      · exact notSecond last
    have notComplement := prime_not_dvd_of_lt prime complementPrime (lower.trans_lt complementLarge)
    simp [upperSwitchSelbergB, notProduct, notComplement]

/-- The loss caused by the physical short prime is covered by the exact
squared compensation from the switched local lemma. -/
theorem upperSwitchSelbergSquare_compensates {N short first second : ℕ} {level cutoff : ℝ}
    (levelLower : 7 ≤ level) (cutoffLower : 3 < cutoff) (shortLower : cutoff ≤ (short : ℝ))
    (shortPrime : short.Prime) (firstPrime : first.Prime) (secondPrime : second.Prime)
    (complementPrime : (N - short * first * second).Prime)
    (complementLarge : level < ((N - short * first * second : ℕ) : ℝ))
    (firstLarge : level < (first : ℝ)) (secondLarge : level < (second : ℝ)) :
    1 ≤ (1 / (1 - 1 / (cutoff - 2)) ^ 2) *
      upperSwitchSelbergHeadIndicator N (short * first * second) *
      upperSwitchSelbergSquare N level (short * first * second) := by
  classical
  have head_indicator :
      upperSwitchSelbergHeadIndicator N (short * first * second) = 1 := by
    apply prod_eq_one
    intro p member
    obtain ⟨prime, _, upper⟩ := upperSwitchSelbergHeadPrimes_facts (mem_filter.mp member).1
    have upperCast : (p : ℝ) ≤ 7 := by exact_mod_cast upper
    exact ite_eq_right (prime_not_dvd_of_lt prime complementPrime ((upperCast.trans levelLower).trans_lt
      complementLarge))
  have shortInverseNonnegative : 0 ≤ 1 / ((short : ℝ) - 2) := by
    exact one_div_nonneg.mpr (by linarith only [cutoffLower, shortLower])
  have deletion := (upperSwitchSelbergDeletedMass_le (N := N) (level := level) shortPrime).trans
    (mul_le_mul_of_nonneg_left (upperSwitchSelbergDenominator_mul_le N short level)
      shortInverseNonnegative)
  have linear_kept :
      upperSwitchSelbergLinearSum N level (short * first * second) =
        ∑ d ∈ (upperSwitchSelbergIndices N level).filter (fun d => ¬ short ∣ d),
          upperSwitchSelbergWeight d := by
    rw [upperSwitchSelbergLinearSum, sum_filter]
    apply sum_congr rfl
    intro d index
    rw [selbergProduct_eq_of_large_complement shortPrime firstPrime secondPrime complementPrime
      complementLarge firstLarge secondLarge index]
    split_ifs <;> simp_all
  have split :
      (∑ d ∈ (upperSwitchSelbergIndices N level).filter (short ∣ ·), upperSwitchSelbergWeight d) +
        upperSwitchSelbergLinearSum N level (short * first * second) =
          upperSwitchSelbergDenominator N level := by
    rw [linear_kept]
    exact sum_filter_add_sum_filter_not (upperSwitchSelbergIndices N level) (short ∣ ·)
      upperSwitchSelbergWeight
  have denominatorPositive : 0 < upperSwitchSelbergDenominator N level :=
    upperSwitchSelbergDenominator_pos (by linarith)
  have cutoffResponse : 1 - 1 / (cutoff - 2) ≤ 1 - 1 / ((short : ℝ) - 2) := by
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (sub_le_sub_right shortLower 2)) 1
  have linear_lower :
      1 - 1 / (cutoff - 2) ≤
        upperSwitchSelbergLinearSum N level (short * first * second) /
          upperSwitchSelbergDenominator N level := by
    apply cutoffResponse.trans
    apply (le_div_iff₀ denominatorPositive).mpr
    rw [sub_mul, one_mul]
    linarith only [deletion, split]
  have positive : 0 < 1 - 1 / (cutoff - 2) := by
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  rw [head_indicator, mul_one, upperSwitchSelbergSquare, one_div, inv_mul_eq_div]
  exact (one_le_div (sq_pos_of_pos positive)).mpr
    (pow_le_pow_left₀ positive.le linear_lower 2)

/-- Apply the local square on the actual physical short and long windows. -/
theorem upperSwitchSelbergSquare_compensates_physical {N short first second : ℕ} {length : ℝ}
    (lengthLower : 90 ≤ length)
    (shortLower : (3 / 32) * length - 1 / 80 ≤ log (short : ℝ))
    (firstLower : (31 / 96) * length ≤ log (first : ℝ))
    (secondLower : (31 / 96) * length ≤ log (second : ℝ))
    (shortPrime : short.Prime) (firstPrime : first.Prime) (secondPrime : second.Prime)
    (complementPrime : (N - short * first * second).Prime)
    (complementLarge : upperSwitchSelbergLevel length < ((N - short * first * second : ℕ) : ℝ)) :
    1 ≤ (1 / (1 - 1 / (upperSwitchSelbergShortCutoff length - 2)) ^ 2) *
      upperSwitchSelbergHeadIndicator N (short * first * second) *
      upperSwitchSelbergSquare N (upperSwitchSelbergLevel length) (short * first * second) := by
  have shortPositive : (0 : ℝ) < short := by exact_mod_cast shortPrime.pos
  have firstPositive : (0 : ℝ) < first := by exact_mod_cast firstPrime.pos
  have secondPositive : (0 : ℝ) < second := by exact_mod_cast secondPrime.pos
  have shortCutoff : upperSwitchSelbergShortCutoff length ≤ (short : ℝ) := by
    rw [upperSwitchSelbergShortCutoff, ← exp_log shortPositive]
    exact exp_le_exp.mpr shortLower
  apply upperSwitchSelbergSquare_compensates (upperSwitchSelbergLevel_ge_seven lengthLower)
    (by linarith [upperSwitchSelbergShortCutoff_gt_seven lengthLower])
    shortCutoff shortPrime firstPrime secondPrime complementPrime complementLarge
  · rw [upperSwitchSelbergLevel, ← exp_log firstPositive]
    exact exp_lt_exp.mpr (by linarith only [lengthLower, firstLower])
  · rw [upperSwitchSelbergLevel, ← exp_log secondPositive]
    exact exp_lt_exp.mpr (by linarith only [lengthLower, secondLower])

#print axioms upperSwitchSelbergSquare_eq_pairSum
#print axioms upperSwitchSelbergSquare_compensates
#print axioms upperSwitchSelbergSquare_compensates_physical

end

end ChenSections.MiddleRevised
