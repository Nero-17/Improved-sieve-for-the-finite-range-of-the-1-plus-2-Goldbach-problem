import ChenSections.MiddleRevisedCentralSelbergG7Finite
import ChenSections.Section4SpectralPowerIntegral
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Finset Real ChenSections.LowerRowProof ChenSections.SectionFour.Directed

noncomputable section

private def lowEulerTerm (p : ℕ) : ℝ :=
  1 / (((p : ℝ) - 2) * sqrt (p : ℝ))

private theorem lowEulerTerm_nonnegative {p : ℕ} (above : 7 < p) : 0 ≤ lowEulerTerm p := by
  have lower : (7 : ℝ) < p := by exact_mod_cast above
  unfold lowEulerTerm
  exact one_div_nonneg.mpr (mul_nonneg (by linarith) (sqrt_nonneg _))

private def lowEulerHead : Finset ℕ := (Icc 8 71).filter Nat.Prime

private def headRoot (p : ℕ) : ℕ := Nat.sqrt (p * 1000000)

private def headCharge (p : ℕ) : ℕ :=
  (1000000000 + (p - 2) * headRoot p - 1) / ((p - 2) * headRoot p)

set_option maxRecDepth 10000 in
private theorem headCharge_certificate :
    ∀ p ∈ lowEulerHead, 0 < headRoot p ∧ 1000000000 ≤ headCharge p * ((p - 2) * headRoot p) := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem headCharge_sum : (∑ p ∈ lowEulerHead, headCharge p) ≤ 138000 := by
  decide +kernel

private theorem head_term_le {p : ℕ} (member : p ∈ lowEulerHead) :
    lowEulerTerm p ≤ (headCharge p : ℝ) / 1000000 := by
  obtain ⟨rootPositive, cost⟩ := headCharge_certificate p member
  have headLower := (mem_Icc.mp (mem_filter.mp member).1).1
  have twoLe : 2 ≤ p := by omega
  have castLower : (8 : ℝ) ≤ p := by exact_mod_cast headLower
  have castRootPositive : (0 : ℝ) < headRoot p := Nat.cast_pos.mpr rootPositive
  have rootSquared : ((headRoot p : ℝ) / 1000) ^ 2 ≤ (p : ℝ) := by
    have natural := Nat.sqrt_le (p * 1000000)
    have real := (Nat.cast_le (α := ℝ)).mpr natural
    push_cast at real
    change (headRoot p : ℝ) * (headRoot p : ℝ) ≤ (p : ℝ) * 1000000 at real
    rw [div_pow]
    exact (div_le_iff₀ (by norm_num)).mpr (by nlinarith only [real])
  have rootCompare : (headRoot p : ℝ) / 1000 ≤ sqrt (p : ℝ) := by
    apply (pow_le_pow_iff_left₀ (div_nonneg castRootPositive.le (by norm_num)) (sqrt_nonneg _)
      (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [sq_sqrt (Nat.cast_nonneg p)]
  have positiveDifference : 0 < (p : ℝ) - 2 := by linarith
  have castCost := (Nat.cast_le (α := ℝ)).mpr cost
  push_cast [Nat.cast_sub twoLe] at castCost
  unfold lowEulerTerm
  calc
    _ ≤ 1 / (((p : ℝ) - 2) * ((headRoot p : ℝ) / 1000)) :=
      one_div_le_one_div_of_le (mul_pos positiveDifference (div_pos castRootPositive (by norm_num)))
        (mul_le_mul_of_nonneg_left rootCompare positiveDifference.le)
    _ = 1000 / (((p : ℝ) - 2) * (headRoot p : ℝ)) := by
      field_simp [positiveDifference.ne', castRootPositive.ne']
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos positiveDifference castRootPositive) (by norm_num)).mpr
      norm_num
      exact castCost

private theorem lowEulerHead_le : (∑ p ∈ lowEulerHead, lowEulerTerm p) ≤ 0.138 := by
  calc
    _ ≤ ∑ p ∈ lowEulerHead, (headCharge p : ℝ) / 1000000 :=
      sum_le_sum fun _ member => head_term_le member
    _ ≤ _ := by
      rw [← sum_div, ← Nat.cast_sum]
      apply (div_le_iff₀ (by norm_num)).mpr
      rw [show (0.138 : ℝ) * 1000000 = (138000 : ℝ) by norm_num]
      exact (Nat.cast_le (α := ℝ)).mpr headCharge_sum

private theorem negative_three_halves {x : ℝ} (positive : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = 1 / (x * sqrt x) := by
  rw [show (-(3 / 2) : ℝ) = -(1 + 1 / 2) by norm_num, rpow_neg positive.le, rpow_add positive,
    rpow_one, ← sqrt_eq_rpow, one_div]

private theorem tail_rpow_le {primes : Finset ℕ} (facts : ∀ p ∈ primes, p.Prime ∧ 71 < p) :
    (∑ p ∈ primes, (p : ℝ) ^ (-(3 / 2) : ℝ)) ≤ (5 / 14) * (1 / 216 + 1 / 3) := by
  classical
  let blocks := primes.image (fun p => p / 2)
  have blockLower (p : ℕ) (member : p ∈ primes) : 36 ≤ p / 2 :=
    (Nat.le_div_iff_mul_le (by decide : (0 : ℕ) < 2)).mpr (facts p member).2
  have oddResidue (p : ℕ) (member : p ∈ primes) : p % 2 = 1 := by
    obtain ⟨prime, lower⟩ := facts p member
    obtain ⟨k, equal⟩ := prime.odd_of_ne_two (by omega)
    omega
  have injection : Set.InjOn (fun p : ℕ => p / 2) primes := by
    intro first firstMember second secondMember equal
    change first / 2 = second / 2 at equal
    have firstEq := Nat.mod_add_div first 2
    have secondEq := Nat.mod_add_div second 2
    rw [oddResidue first firstMember, equal] at firstEq
    rw [oddResidue second secondMember] at secondEq
    exact firstEq.symm.trans secondEq
  have blockCast (p : ℕ) (member : p ∈ blocks) : (36 : ℝ) ≤ p := by
    obtain ⟨before, beforeMember, rfl⟩ := mem_image.mp member
    exact_mod_cast blockLower before beforeMember
  have localPower (p : ℕ) (member : p ∈ primes) :
      (p : ℝ) ^ (-(3 / 2) : ℝ) ≤
        (2 : ℝ) ^ (-(3 / 2) : ℝ) * ((p / 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
    have positive : (0 : ℝ) < ((p / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p / 2 from (by decide : (0 : ℕ) < 36).trans_le (blockLower p member))
    have productLe : 2 * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p 2
    rw [← mul_rpow (by norm_num) positive.le]
    exact rpow_le_rpow_of_nonpos (mul_pos (by norm_num) positive) productLe (by norm_num)
  have rootTwo : (7 / 5 : ℝ) ≤ sqrt (2 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 5) (sqrt_nonneg _)
      (by decide : (2 : ℕ) ≠ 0)).mp
    rw [sq_sqrt (by norm_num)]
    norm_num
  have twoFactor : (2 : ℝ) ^ (-(3 / 2) : ℝ) ≤ 5 / 14 := by
    rw [negative_three_halves (by norm_num)]
    calc
      _ ≤ 1 / (2 * (7 / 5)) := one_div_le_one_div_of_le (by norm_num)
        (mul_le_mul_of_nonneg_left rootTwo (by norm_num))
      _ = _ := by norm_num
  have rootBlock : sqrt (36 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  have blockTail := ChenSections.Section4Spectrum.power_tail_at (3 / 2) 36 (by norm_num) (by norm_num) blocks blockCast
  rw [negative_three_halves (by norm_num : (0 : ℝ) < 36),
    show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num,
    rpow_neg (by norm_num : (0 : ℝ) ≤ 36), ← sqrt_eq_rpow, rootBlock] at blockTail
  norm_num at blockTail
  calc
    _ ≤ ∑ p ∈ primes, (2 : ℝ) ^ (-(3 / 2) : ℝ) * ((p / 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
      sum_le_sum localPower
    _ = (2 : ℝ) ^ (-(3 / 2) : ℝ) * (∑ p ∈ blocks, (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
      dsimp only [blocks]
      rw [mul_sum, sum_image injection]
    _ ≤ _ := mul_le_mul twoFactor (by norm_num at blockTail ⊢; exact blockTail)
      (sum_nonneg fun _ _ => by positivity) (by norm_num)

private theorem lowEulerTail_le {primes : Finset ℕ} (facts : ∀ p ∈ primes, p.Prime ∧ 71 < p) :
    (∑ p ∈ primes, lowEulerTerm p) ≤ 0.125 := by
  have localTerm (p : ℕ) (member : p ∈ primes) :
      lowEulerTerm p ≤ (36 / 35) * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    have lower : (72 : ℝ) ≤ p := by exact_mod_cast (show 72 ≤ p from (facts p member).2)
    have positive : 0 < (p : ℝ) := by linarith
    have pMinusTwo : 0 < (p : ℝ) - 2 := by linarith
    have factor :
        lowEulerTerm p = ((p : ℝ) / ((p : ℝ) - 2)) * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [lowEulerTerm, negative_three_halves positive]
      field_simp [positive.ne', pMinusTwo.ne', (sqrt_pos.mpr positive).ne']
    have ratio : (p : ℝ) / ((p : ℝ) - 2) ≤ 36 / 35 :=
      (div_le_div_iff₀ pMinusTwo (by norm_num)).mpr (by linarith)
    rw [factor]
    exact mul_le_mul_of_nonneg_right ratio (by positivity)
  calc
    _ ≤ ∑ p ∈ primes, (36 / 35) * (p : ℝ) ^ (-(3 / 2) : ℝ) := sum_le_sum localTerm
    _ ≤ (36 / 35) * ((5 / 14) * (1 / 216 + 1 / 3)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_rpow_le facts) (by norm_num)
    _ ≤ _ := by norm_num

private theorem lowEulerSum_le (primes : Finset ℕ)
    (facts : ∀ p ∈ primes, p.Prime ∧ 7 < p) : (∑ p ∈ primes, lowEulerTerm p) ≤ 0.263 := by
  classical
  have inclusion : primes.filter (· ≤ 71) ⊆ lowEulerHead := by
    intro p member
    obtain ⟨original, below⟩ := mem_filter.mp member
    obtain ⟨prime, above⟩ := facts p original
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨above, below⟩, prime⟩
  have head := (sum_le_sum_of_subset_of_nonneg (f := lowEulerTerm) inclusion
    (fun p member _ => lowEulerTerm_nonnegative (mem_Icc.mp (mem_filter.mp member).1).1)).trans lowEulerHead_le
  have tail := lowEulerTail_le (primes := primes.filter (fun p => ¬ p ≤ 71)) (fun p member =>
    ⟨(facts p (mem_filter.mp member).1).1, lt_of_not_ge (mem_filter.mp member).2⟩)
  rw [← sum_filter_add_sum_filter_not primes (· ≤ 71) lowEulerTerm]
  linarith only [head, tail]

private theorem sqrt_prod_nat (primes : Finset ℕ) :
    sqrt (∏ p ∈ primes, (p : ℝ)) = ∏ p ∈ primes, sqrt (p : ℝ) := by
  classical
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p rest missing inductionHypothesis =>
    rw [prod_insert missing, prod_insert missing, sqrt_mul (Nat.cast_nonneg p), inductionHypothesis]

private theorem squarefree_low_weight {r : ℕ} (squarefree : Squarefree r) :
    upperSwitchSelbergWeight r / sqrt (r : ℝ) = ∏ p ∈ r.primeFactors, lowEulerTerm p := by
  have castFactorization : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree squarefree).symm
  have sqrtFactorization := (congrArg sqrt castFactorization).trans (sqrt_prod_nat r.primeFactors)
  rw [upperSwitchSelbergWeight, sqrtFactorization, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  rw [div_div, lowEulerTerm]

set_option maxRecDepth 10000 in
private theorem lowEulerExp_le : exp 0.263 ≤ 1.307 := by
  let approximation := expRational 0.263
  have bound := (approximation.sound (by decide +kernel)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show approximation.hi ≤ (1.307 : ℚ) by decide +kernel))
  norm_num at bound ⊢
  exact bound

/-- The low-conductor common-principal weights sum to at most 1.307. -/
theorem commonFrequency_lowSelbergWeightSum_le (N : ℕ) (level : ℝ) :
    (∑ r ∈ upperSwitchSelbergIndices N level, upperSwitchSelbergWeight r / sqrt (r : ℝ)) ≤ 1.307 := by
  classical
  let primes := upperSwitchSelbergG7PrimeSupport level
  have imageSubset : ((upperSwitchSelbergIndices N level).image Nat.primeFactors) ⊆ primes.powerset := by
    intro factors member
    obtain ⟨r, index, rfl⟩ := mem_image.mp member
    apply mem_powerset.mpr
    intro p member
    obtain ⟨prime, above, _, below⟩ := upperSwitchSelbergIndex_primeFacts index member
    exact mem_upperSwitchSelbergG7PrimeSupport.mpr ⟨prime, above, below⟩
  have facts (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 7 < p := by
    obtain ⟨prime, above, _⟩ := mem_upperSwitchSelbergG7PrimeSupport.mp member
    exact ⟨prime, above⟩
  calc
    _ = ∑ factors ∈ (upperSwitchSelbergIndices N level).image Nat.primeFactors,
        ∏ p ∈ factors, lowEulerTerm p := by
      rw [sum_image]
      · exact sum_congr rfl fun _ index => squarefree_low_weight (mem_upperSwitchSelbergIndices.mp index).2.2.1
      · intro r first s second equal
        simpa only [Nat.prod_primeFactors_of_squarefree (mem_upperSwitchSelbergIndices.mp first).2.2.1,
          Nat.prod_primeFactors_of_squarefree (mem_upperSwitchSelbergIndices.mp second).2.2.1] using
          congrArg (fun factors : Finset ℕ => ∏ p ∈ factors, p) equal
    _ ≤ ∑ factors ∈ primes.powerset, ∏ p ∈ factors, lowEulerTerm p :=
      sum_le_sum_of_subset_of_nonneg imageSubset fun factors member _ =>
        prod_nonneg fun p factor => lowEulerTerm_nonnegative (facts p (mem_powerset.mp member factor)).2
    _ = ∏ p ∈ primes, (1 + lowEulerTerm p) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ primes, exp (lowEulerTerm p) :=
      prod_le_prod₀ (fun p member => add_nonneg zero_le_one (lowEulerTerm_nonnegative (facts p member).2))
        (fun p _ => by linarith only [add_one_le_exp (lowEulerTerm p)])
    _ = exp (∑ p ∈ primes, lowEulerTerm p) := (exp_sum _ _).symm
    _ ≤ exp 0.263 := exp_le_exp.mpr (lowEulerSum_le primes facts)
    _ ≤ _ := lowEulerExp_le

#print axioms commonFrequency_lowSelbergWeightSum_le

end

end ChenSections.MiddleRevised
