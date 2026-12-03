import ChenSections.MiddleRevisedCentralSelberg

namespace ChenSections.MiddleRevised

open Finset

noncomputable section

/-- The local Selberg polynomial on the integer representatives of the units. -/
def upperSwitchSelbergUnitB (p distinguished unit : ℕ) : ℝ :=
  1 - ((p : ℝ) - 1) * (if unit = distinguished then 1 else 0)

/-- The constant Fourier coefficient of a function on the nonzero residues. -/
def upperSwitchSelbergUnitMean (p : ℕ) (weight : ℕ → ℝ) : ℝ :=
  (∑ unit ∈ Icc 1 (p - 1), weight unit) / ((p : ℝ) - 1)

private theorem unit_count {p : ℕ} (prime : p.Prime) :
    ((Icc 1 (p - 1)).card : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub prime.one_le, Nat.cast_one]

private theorem distinguished_unit {N p : ℕ} (prime : p.Prime) (notDivides : ¬ p ∣ N) :
    N % p ∈ Icc 1 (p - 1) := by
  have positive : N % p ≠ 0 := fun zero => notDivides (Nat.dvd_of_mod_eq_zero zero)
  have upper := Nat.mod_lt N prime.pos
  exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- On units the linear Selberg factor has mean zero. -/
theorem upperSwitchSelbergUnitB_mean {N p : ℕ} (prime : p.Prime) (notDivides : ¬ p ∣ N) :
    upperSwitchSelbergUnitMean p (upperSwitchSelbergUnitB p (N % p)) = 0 := by
  classical
  have indicator :
      (∑ unit ∈ Icc 1 (p - 1), if unit = N % p then (1 : ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem (N % p) (distinguished_unit prime notDivides)]
    · simp
    · intro unit _ distinct
      simp [distinct]
  unfold upperSwitchSelbergUnitMean upperSwitchSelbergUnitB
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, unit_count prime, ← mul_sum, indicator]
  simp

/-- The pointwise identity underlying the diagonal character coefficient. -/
theorem upperSwitchSelbergUnitB_sq (p distinguished unit : ℕ) :
    upperSwitchSelbergUnitB p distinguished unit ^ 2 =
      (p : ℝ) - 2 - ((p : ℝ) - 3) * upperSwitchSelbergUnitB p distinguished unit := by
  by_cases selected : unit = distinguished <;> simp [upperSwitchSelbergUnitB, selected] <;> ring

/-- On units the quadratic Selberg factor has constant Fourier coefficient (p-2). -/
theorem upperSwitchSelbergUnitB_sq_mean {N p : ℕ} (prime : p.Prime) (notDivides : ¬ p ∣ N) :
    upperSwitchSelbergUnitMean p (fun unit => upperSwitchSelbergUnitB p (N % p) unit ^ 2) =
      (p : ℝ) - 2 := by
  have castLower : (2 : ℝ) ≤ p := by exact_mod_cast prime.two_le
  have denominator : (p : ℝ) - 1 ≠ 0 := by linarith
  have sumZero := upperSwitchSelbergUnitB_mean prime notDivides
  unfold upperSwitchSelbergUnitMean at sumZero ⊢
  have linearSum : (∑ unit ∈ Icc 1 (p - 1), upperSwitchSelbergUnitB p (N % p) unit) = 0 :=
    (div_eq_zero_iff.mp sumZero).resolve_right denominator
  simp_rw [upperSwitchSelbergUnitB_sq, sum_sub_distrib, sum_const, nsmul_eq_mul,
    unit_count prime, ← mul_sum, linearSum, mul_zero, sub_zero]
  field_simp

/-- The (g_p) normalization from the head and sieve products. -/
def upperSwitchSelbergSurvival (p : ℕ) : ℝ :=
  1 - 1 / ((p : ℝ) - 1)

theorem upperSwitchSelbergSurvival_pos {p : ℕ} (aboveTwo : 2 < p) :
    0 < upperSwitchSelbergSurvival p := by
  have lower : (2 : ℝ) < p := by exact_mod_cast aboveTwo
  unfold upperSwitchSelbergSurvival
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

theorem upperSwitchSelbergSurvival_inv {p : ℕ} (aboveTwo : 2 < p) :
    (upperSwitchSelbergSurvival p)⁻¹ = 1 + 1 / ((p : ℝ) - 2) := by
  have lower : (2 : ℝ) < p := by exact_mod_cast aboveTwo
  have first : (p : ℝ) - 1 ≠ 0 := by linarith
  have second : (p : ℝ) - 2 ≠ 0 := by linarith
  have fraction : upperSwitchSelbergSurvival p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    unfold upperSwitchSelbergSurvival
    field_simp [first]
    ring
  rw [fraction, inv_div]
  field_simp [second]
  ring

/-- The exact head primes, disjoint from every Selberg index. -/
def upperSwitchSelbergHeadPrimes : Finset ℕ := {3, 5, 7}

theorem upperSwitchSelbergHeadPrimes_facts {p : ℕ}
    (member : p ∈ upperSwitchSelbergHeadPrimes) : p.Prime ∧ 2 < p ∧ p ≤ 7 := by
  exact (show ∀ q ∈ upperSwitchSelbergHeadPrimes, q.Prime ∧ 2 < q ∧ q ≤ 7 by decide) p member

/-- The head coefficient (V_{m h}), dropping primes that divide (N). -/
def upperSwitchSelbergHeadDensity (N : ℕ) : ℝ :=
  ∏ p ∈ upperSwitchSelbergHeadPrimes.filter (fun p => ¬ p ∣ N), upperSwitchSelbergSurvival p

theorem upperSwitchSelbergHeadDensity_pos (N : ℕ) : 0 < upperSwitchSelbergHeadDensity N :=
  prod_pos fun _ member =>
    upperSwitchSelbergSurvival_pos (upperSwitchSelbergHeadPrimes_facts (mem_filter.mp member).1).2.1

theorem upperSwitchSelbergHeadProduct :
    (∏ p ∈ upperSwitchSelbergHeadPrimes, upperSwitchSelbergSurvival p) = (5 / 16 : ℝ) := by
  rw [upperSwitchSelbergHeadPrimes,
    prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
    prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)), prod_singleton]
  norm_num [upperSwitchSelbergSurvival]

/-- A head indicator has mean (g_p) whenever (p) is retained in the head. -/
theorem upperSwitchSelbergHeadIndicator_mean {N p : ℕ} (prime : p.Prime)
    (notDivides : ¬ p ∣ N) :
    upperSwitchSelbergUnitMean p (fun unit => if unit = N % p then 0 else 1) =
      upperSwitchSelbergSurvival p := by
  have pointwise (unit : ℕ) : (if unit = N % p then 0 else 1 : ℝ) =
      1 - (if unit = N % p then 1 else 0) := by split_ifs <;> norm_num
  have indicator :
      (∑ unit ∈ Icc 1 (p - 1), if unit = N % p then (1 : ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem (N % p) (distinguished_unit prime notDivides)]
    · simp
    · intro unit _ distinct
      simp [distinct]
  have castLower : (2 : ℝ) ≤ p := by exact_mod_cast prime.two_le
  have denominator : (p : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [upperSwitchSelbergUnitMean, pointwise, sum_sub_distrib, sum_const, nsmul_eq_mul,
    unit_count prime, indicator, upperSwitchSelbergSurvival]
  field_simp

/-- The product of the local principal coefficients from a pair of Selberg
indices, evaluated at the physical integer `m`. -/
def upperSwitchSelbergPairPrincipal (m d e : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors ∪ e.primeFactors,
    if p ∈ d.primeFactors ∧ p ∈ e.primeFactors ∧ ¬ p ∣ m then (p : ℝ) - 2 else 0

/-- The pair coefficient equals the principal projection on units, with the
physical unit mask at every prime of the pair's modulus. -/
theorem upperSwitchSelbergPairPrincipal_eq_mean {N m d e : ℕ} {level : ℝ}
    (firstIndex : d ∈ upperSwitchSelbergIndices N level)
    (secondIndex : e ∈ upperSwitchSelbergIndices N level) :
    upperSwitchSelbergPairPrincipal m d e =
      ∏ p ∈ d.primeFactors ∪ e.primeFactors, if p ∣ m then 0 else
        upperSwitchSelbergUnitMean p (fun unit =>
          (if p ∈ d.primeFactors then upperSwitchSelbergUnitB p (N % p) unit else 1) *
          (if p ∈ e.primeFactors then upperSwitchSelbergUnitB p (N % p) unit else 1)) := by
  unfold upperSwitchSelbergPairPrincipal
  apply prod_congr rfl
  intro p inUnion
  have facts : p.Prime ∧ ¬ p ∣ N := by
    rcases mem_union.mp inUnion with first | second
    · exact ⟨(upperSwitchSelbergIndex_primeFacts firstIndex first).1,
        (upperSwitchSelbergIndex_primeFacts firstIndex first).2.2.1⟩
    · exact ⟨(upperSwitchSelbergIndex_primeFacts secondIndex second).1,
        (upperSwitchSelbergIndex_primeFacts secondIndex second).2.2.1⟩
  by_cases divides : p ∣ m
  · simp [divides]
  by_cases first : p ∈ d.primeFactors <;> by_cases second : p ∈ e.primeFactors
  · simpa [first, second, divides, pow_two] using
      (upperSwitchSelbergUnitB_sq_mean facts.1 facts.2).symm
  · simp [first, second, divides, upperSwitchSelbergUnitB_mean facts.1 facts.2]
  · simp [first, second, divides, upperSwitchSelbergUnitB_mean facts.1 facts.2]
  · exact ((mem_union.mp inUnion).elim first second).elim

private theorem pairPrincipal_zero_of_ne {m d e : ℕ} (firstSquarefree : Squarefree d)
    (secondSquarefree : Squarefree e) (distinct : d ≠ e) :
    upperSwitchSelbergPairPrincipal m d e = 0 := by
  classical
  by_contra nonzero
  unfold upperSwitchSelbergPairPrincipal at nonzero
  have common (p : ℕ) (member : p ∈ d.primeFactors ∪ e.primeFactors) :
      p ∈ d.primeFactors ∧ p ∈ e.primeFactors ∧ ¬ p ∣ m := by
    by_contra outside
    exact (prod_ne_zero_iff.mp nonzero p member) (ite_eq_right outside)
  have same : d.primeFactors = e.primeFactors :=
    Subset.antisymm (fun p member => (common p (mem_union_left _ member)).2.1)
      (fun p member => (common p (mem_union_right _ member)).1)
  apply distinct
  rw [← Nat.prod_primeFactors_of_squarefree firstSquarefree, same,
    Nat.prod_primeFactors_of_squarefree secondSquarefree]

private theorem pairPrincipal_weight_diag {N m d : ℕ} {level : ℝ}
    (index : d ∈ upperSwitchSelbergIndices N level) :
    upperSwitchSelbergWeight d * upperSwitchSelbergWeight d *
      upperSwitchSelbergPairPrincipal m d d =
        if ∀ p ∈ d.primeFactors, ¬ p ∣ m then upperSwitchSelbergWeight d else 0 := by
  classical
  unfold upperSwitchSelbergPairPrincipal
  rw [union_self]
  by_cases unitMask : ∀ p ∈ d.primeFactors, ¬ p ∣ m
  · rw [ite_eq_left unitMask, mul_assoc]
    have cancellation :
        upperSwitchSelbergWeight d *
          (∏ p ∈ d.primeFactors, if p ∈ d.primeFactors ∧ p ∈ d.primeFactors ∧ ¬ p ∣ m
            then (p : ℝ) - 2 else 0) = 1 := by
      rw [upperSwitchSelbergWeight, ← prod_mul_distrib]
      apply prod_eq_one
      intro p member
      rw [ite_eq_left ⟨member, member, unitMask p member⟩]
      have lower : (7 : ℝ) < p := by
        exact_mod_cast (upperSwitchSelbergIndex_primeFacts index member).2.1
      exact div_mul_cancel₀ _ (by linarith)
    rw [cancellation, mul_one]
  · rw [ite_eq_right unitMask]
    push Not at unitMask
    obtain ⟨p, member, divides⟩ := unitMask
    rw [prod_eq_zero member (ite_eq_right fun condition => condition.2.2 divides), mul_zero]

/-- The all-principal coefficient of the exact square before compensation. -/
def upperSwitchSelbergPrincipalCoefficient (N : ℕ) (level : ℝ) (m : ℕ) : ℝ :=
  upperSwitchSelbergHeadDensity N *
    (∑ d ∈ upperSwitchSelbergIndices N level, ∑ e ∈ upperSwitchSelbergIndices N level,
      upperSwitchSelbergWeight d * upperSwitchSelbergWeight e *
        upperSwitchSelbergPairPrincipal m d e) / upperSwitchSelbergDenominator N level ^ 2

/-- Only identical squarefree indices contribute to the all-principal coefficient. -/
theorem upperSwitchSelbergPrincipalCoefficient_eq (N : ℕ) (level : ℝ) (m : ℕ) :
    upperSwitchSelbergPrincipalCoefficient N level m =
      upperSwitchSelbergHeadDensity N *
        (∑ d ∈ upperSwitchSelbergIndices N level,
          if ∀ p ∈ d.primeFactors, ¬ p ∣ m then upperSwitchSelbergWeight d else 0) /
        upperSwitchSelbergDenominator N level ^ 2 := by
  unfold upperSwitchSelbergPrincipalCoefficient
  congr 2
  apply sum_congr rfl
  intro d index
  rw [sum_eq_single_of_mem d index]
  · exact pairPrincipal_weight_diag index
  · intro e other distinct
    rw [pairPrincipal_zero_of_ne (mem_upperSwitchSelbergIndices.mp index).2.2.1
      (mem_upperSwitchSelbergIndices.mp other).2.2.1 distinct.symm, mul_zero]

theorem upperSwitchSelbergPrincipalCoefficient_bounds {N m : ℕ} {level : ℝ}
    (levelLower : 1 ≤ level) :
    0 ≤ upperSwitchSelbergPrincipalCoefficient N level m ∧
      upperSwitchSelbergPrincipalCoefficient N level m ≤
        upperSwitchSelbergHeadDensity N / upperSwitchSelbergDenominator N level := by
  rw [upperSwitchSelbergPrincipalCoefficient_eq]
  have densityPositive := upperSwitchSelbergHeadDensity_pos N
  have denominatorPositive := upperSwitchSelbergDenominator_pos (N := N) levelLower
  refine ⟨div_nonneg (mul_nonneg densityPositive.le (sum_nonneg fun d _ => ?_)) (sq_nonneg _), ?_⟩
  · split_ifs <;> simp [upperSwitchSelbergWeight_nonneg]
  have sumBound :
      (∑ d ∈ upperSwitchSelbergIndices N level,
        if ∀ p ∈ d.primeFactors, ¬ p ∣ m then upperSwitchSelbergWeight d else 0) ≤
        upperSwitchSelbergDenominator N level := by
    apply sum_le_sum
    intro d _
    split_ifs <;> simp [upperSwitchSelbergWeight_nonneg]
  calc
    _ ≤ upperSwitchSelbergHeadDensity N * upperSwitchSelbergDenominator N level /
        upperSwitchSelbergDenominator N level ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sumBound densityPositive.le) (sq_nonneg _)
    _ = _ := by field_simp [denominatorPositive.ne']

#print axioms upperSwitchSelbergPairPrincipal_eq_mean
#print axioms upperSwitchSelbergPrincipalCoefficient_eq
#print axioms upperSwitchSelbergPrincipalCoefficient_bounds

end

end ChenSections.MiddleRevised
