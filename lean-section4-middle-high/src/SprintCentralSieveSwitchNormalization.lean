import SwitchedNormalization

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem centralTailPrime_large {p : ℕ} (prime : p.Prime) (above : 7 < p) : 11 ≤ p := by
  by_contra! below
  interval_cases p <;> norm_num [Nat.prime_def_lt] at prime

/-- The missing lower tail completes the all-active volume, leaving exactly
the missing primes strictly between the ordinary cutoff and the switched radius. -/
theorem central_switched_normalization_split {N : ℕ} {radius : ℝ}
    (numberPositive : 0 < N)
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (cutoffLeRadius : exp ((3 / 32 : ℝ) * log (N : ℝ)) ≤ radius) :
    sieveScale N * switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList =
      ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
        switchedOmittedSurvival N radius := by
  let cutoff := exp ((3 / 32 : ℝ) * log (N : ℝ))
  let belowCutoff := ordinaryPrimePrefix ⌊cutoff⌋₊
  let missing := switchedMissingPrimes N ⌊radius⌋₊
  let omitted := omittedSwitchedPrimes N radius
  have cutoffNonnegative : 0 ≤ cutoff := (exp_pos _).le
  have radiusNonnegative : 0 ≤ radius := cutoffNonnegative.trans cutoffLeRadius
  have lowerPart : missing.filter (fun p => p ≤ ⌊cutoff⌋₊) =
      belowCutoff.filter (fun p => p ∣ N) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨inMissing, below⟩
      obtain ⟨inUniverse, divides⟩ := mem_filter.mp inMissing
      obtain ⟨large, _, prime⟩ := switchedEligiblePrimes_spec inUniverse
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le below), by omega, prime⟩, divides⟩
    · rintro ⟨inPrefix, divides⟩
      obtain ⟨inRange, large, prime⟩ := mem_filter.mp inPrefix
      have below : p ≤ ⌊cutoff⌋₊ := Nat.le_of_lt_succ (mem_range.mp inRange)
      have radiusBound : p ≤ ⌊radius⌋₊ := below.trans (Nat.floor_mono cutoffLeRadius)
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨centralTailPrime_large prime large,
        radiusBound⟩, prime⟩, divides⟩, below⟩
  have upperPart : missing.filter (fun p => ¬p ≤ ⌊cutoff⌋₊) = omitted := by
    ext p
    change p ∈ missing.filter (fun p => ¬p ≤ ⌊cutoff⌋₊) ↔
      p ∈ N.primeFactors.filter (fun p : ℕ => cutoff < (p : ℝ) ∧ (p : ℝ) ≤ radius)
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨inMissing, above⟩
      obtain ⟨inUniverse, divides⟩ := mem_filter.mp inMissing
      obtain ⟨_, radiusBound, prime⟩ := switchedEligiblePrimes_spec inUniverse
      have largerCutoff := (Nat.floor_lt cutoffNonnegative).mp (lt_of_not_ge above)
      exact ⟨Nat.mem_primeFactors.mpr ⟨prime, divides, numberPositive.ne'⟩, largerCutoff,
        (Nat.le_floor_iff radiusNonnegative).mp radiusBound⟩
    · rintro ⟨isFactor, above, beforeRadius⟩
      obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp isFactor
      have aboveSeven : 7 < p := by exact_mod_cast headBelow.trans_lt above
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨centralTailPrime_large prime aboveSeven,
        (Nat.le_floor_iff radiusNonnegative).mpr beforeRadius⟩, prime⟩, divides⟩,
        not_le_of_gt ((Nat.floor_lt cutoffNonnegative).mpr above)⟩
  have volume :
      (∏ p ∈ belowCutoff, (1 - ordinaryLocalDensity N p)) =
        ∏ p ∈ belowCutoff.filter (fun p => ¬p ∣ N), switchedVirtualSurvival p :=
    density_product_eq_filter N belowCutoff
      (fun p member => (show 2 < 7 by decide).trans (mem_filter.mp member).2.1)
  have virtualProduct :
      switchedVirtualSurvivalProduct missing.toList =
        (∏ p ∈ belowCutoff.filter (fun p => p ∣ N), switchedVirtualSurvival p) *
          ∏ p ∈ omitted, switchedVirtualSurvival p := by
    unfold switchedVirtualSurvivalProduct
    have fromList : (missing.toList.map switchedVirtualSurvival).prod =
        ∏ p ∈ missing, switchedVirtualSurvival p := by simp
    rw [fromList, ← prod_filter_mul_prod_filter_not missing (fun p => p ≤ ⌊cutoff⌋₊),
      lowerPart, upperPart]
  have wholeVolume :
      (∏ p ∈ belowCutoff.filter (fun p => p ∣ N), switchedVirtualSurvival p) *
        (∏ p ∈ belowCutoff.filter (fun p => ¬p ∣ N), switchedVirtualSurvival p) =
          switchedAllActiveTailVolume N :=
    prod_filter_mul_prod_filter_not belowCutoff (fun p => p ∣ N) _
  rw [ordinaryScale_head_mul_tail headBelow]
  change ((N : ℝ) / 6) * ordinaryHeadVolume N * (∏ p ∈ belowCutoff, (1 - ordinaryLocalDensity N p)) *
      switchedVirtualSurvivalProduct missing.toList =
        ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
          ∏ p ∈ omitted, switchedVirtualSurvival p
  rw [volume, virtualProduct, ← wholeVolume]
  ring

/-- The Bernoulli bound controls the product of the independent omitted-prime
survival probabilities in terms of their sum. -/
private theorem central_one_sub_sum_le_product {α : Type*} (indices : Finset α)
    (density : α → ℝ) (nonnegative : ∀ p ∈ indices, 0 ≤ density p)
    (atMostOne : ∀ p ∈ indices, density p ≤ 1) :
    1 - (∑ p ∈ indices, density p) ≤ ∏ p ∈ indices, (1 - density p) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | insert p rest fresh inductionHypothesis =>
    have headNonnegative := nonnegative p (mem_insert_self _ _)
    have headAtMostOne := atMostOne p (mem_insert_self _ _)
    have tailNonnegative : 0 ≤ ∑ q ∈ rest, density q :=
      sum_nonneg fun _ member => nonnegative _ (mem_insert_of_mem member)
    have tail := inductionHypothesis (fun q member => nonnegative q (mem_insert_of_mem member))
      (fun q member => atMostOne q (mem_insert_of_mem member))
    rw [sum_insert fresh, prod_insert fresh]
    calc
      _ ≤ (1 - density p) * (1 - (∑ q ∈ rest, density q)) := by
        nlinarith only [mul_nonneg headNonnegative tailNonnegative]
      _ ≤ _ := mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr headAtMostOne)

theorem central_switched_omitted_normalization {N : ℕ} {radius charge : ℝ}
    (lengthPositive : 0 < log (N : ℝ))
    (cutoffLower : (77 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (chargeNonnegative : 0 ≤ charge) (chargeUpper : charge ≤ 2 / 5) :
    0 < switchedOmittedSurvival N radius ∧
      charge / switchedOmittedSurvival N radius ≤
        charge + switchedOmittedHalfMark N radius := by
  let primes := omittedSwitchedPrimes N radius
  let mass := ∑ p ∈ primes, 1 / ((p : ℝ) - 1)
  have above (p : ℕ) (member : p ∈ primes) : (77 : ℝ) < p :=
    cutoffLower.trans (mem_filter.mp member).2.1
  have densityBounds (p : ℕ) (member : p ∈ primes) :
      0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 := by
    have positive : 0 < (p : ℝ) - 1 := by linarith [above p member]
    exact ⟨div_nonneg zero_le_one positive.le, (div_le_one positive).mpr (by linarith [above p member])⟩
  have massNonnegative : 0 ≤ mass := sum_nonneg fun p member => (densityBounds p member).1
  have massSmall : mass < 5 / 27 := by
    calc
      _ ≤ ∑ _p ∈ primes, (1 : ℝ) / 76 :=
        sum_le_sum fun p member =>
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [above p member])
      _ = ((primes.card : ℝ) * (1 / 76)) := by simp [nsmul_eq_mul]
      _ ≤ (10 : ℝ) * (1 / 76) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast omittedSwitchedPrimes_card_le lengthPositive radius) (by norm_num)
      _ < _ := by norm_num
  have denominator : 0 < 1 - mass := by linarith
  have productBound : 1 - mass ≤ switchedOmittedSurvival N radius :=
    central_one_sub_sum_le_product primes (fun p : ℕ => 1 / ((p : ℝ) - 1))
      (fun p member => (densityBounds p member).1) (fun p member => (densityBounds p member).2)
  refine ⟨denominator.trans_le productBound, ?_⟩
  have rebate := switchedRefund_arithmetic massNonnegative massSmall
  change _ ≤ charge + mass / 2
  calc
    _ ≤ charge / (1 - mass) :=
      div_le_div_of_nonneg_left chargeNonnegative denominator productBound
    _ = charge + charge * mass / (1 - mass) := by field_simp; ring
    _ ≤ charge + ((2 / 5) * mass / (1 - mass)) :=
      add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right chargeUpper massNonnegative) denominator.le) _
    _ ≤ _ := add_le_add_right rebate _

#print axioms central_switched_normalization_split
#print axioms central_switched_omitted_normalization

end

end UnifiedSievePilot
