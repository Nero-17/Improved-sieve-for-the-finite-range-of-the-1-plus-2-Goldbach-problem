import ChenSections.MiddleRevisedCentralFrequencyDivisorMass

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

private theorem commonFrequency_support_local_nonneg {level : ℝ} {p : ℕ}
    (member : p ∈ upperSwitchSelbergG7PrimeSupport level) : 0 ≤ (p : ℝ) - 2 := by
  have above : (7 : ℝ) < p := by exact_mod_cast (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1
  linarith only [above]

private theorem commonFrequency_local_harmonic_product_le (level : ℝ) {coefficient cap : ℝ}
    (coefficientNonneg : 0 ≤ coefficient) (capBound : coefficient * 0.0359 ≤ cap) :
    (∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + (coefficient / ((p : ℝ) - 2)) / (p : ℝ))) ≤ exp cap := by
  have primeSum := commonFrequency_prime_inverseProduct_sum_le (upperSwitchSelbergG7PrimeSupport level)
    (fun p member => ⟨(mem_upperSwitchSelbergG7PrimeSupport.mp member).1, (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1⟩)
  apply commonFrequency_euler_product_le
  · intro p member
    exact div_nonneg (div_nonneg coefficientNonneg (commonFrequency_support_local_nonneg member)) (Nat.cast_nonneg _)
  · calc
      _ = coefficient * (∑ p ∈ upperSwitchSelbergG7PrimeSupport level, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by rw [div_div, mul_comm ((p : ℝ) - 2), mul_one_div])
      _ ≤ _ := (mul_le_mul_of_nonneg_left primeSum coefficientNonneg).trans capBound

theorem commonFrequency_selbergWeight_sum_le (N : ℕ) {level : ℝ} (levelNonneg : 0 ≤ level) :
    upperSwitchSelbergDenominator N level ≤ exp (1 / 9) * commonFrequencyCoprimeHarmonic N level := by
  have bound := commonFrequency_multiplicative_harmonic_le N levelNonneg (fun p => 2 / ((p : ℝ) - 2))
    (fun _ member => div_nonneg (by norm_num) (commonFrequency_support_local_nonneg member))
  have source : upperSwitchSelbergDenominator N level =
      ∑ n ∈ upperSwitchSelbergIndices N level, (∏ p ∈ n.primeFactors, (1 + 2 / ((p : ℝ) - 2))) / (n : ℝ) := by
    unfold upperSwitchSelbergDenominator
    apply Finset.sum_congr rfl
    intro n member
    have positive : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_upperSwitchSelbergIndices.mp member).1
    rw [← commonFrequency_self_mul_selbergWeight_eq_product member]
    field_simp [positive.ne']
  rw [source]
  exact bound.trans ((mul_le_mul_of_nonneg_left (commonFrequency_local_harmonic_product_le level
    (by norm_num) (by norm_num : (2 : ℝ) * 0.0359 ≤ 1 / 9)) (commonFrequency_coprimeHarmonic_nonneg N level)).trans_eq (mul_comm _ _))

theorem commonFrequency_selbergC_reciprocal_sum_le (N : ℕ) {level : ℝ} (levelNonneg : 0 ≤ level) :
    (∑ n ∈ upperSwitchSelbergIndices N level, commonFrequencySelbergC n / (n : ℝ)) ≤
      exp (1 / 18) * commonFrequencyCoprimeHarmonic N level := by
  have bound := commonFrequency_multiplicative_harmonic_le N levelNonneg (fun p => 1 / ((p : ℝ) - 2))
    (fun _ member => div_nonneg (by norm_num) (commonFrequency_support_local_nonneg member))
  calc
    _ = ∑ n ∈ upperSwitchSelbergIndices N level, (∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2))) / (n : ℝ) :=
      Finset.sum_congr rfl (fun n member => by rw [commonFrequency_selbergC_eq_product member])
    _ ≤ _ := bound.trans ((mul_le_mul_of_nonneg_left (commonFrequency_local_harmonic_product_le level
      (by norm_num) (by norm_num : (1 : ℝ) * 0.0359 ≤ 1 / 18)) (commonFrequency_coprimeHarmonic_nonneg N level)).trans_eq (mul_comm _ _))

private theorem commonFrequency_squarefree_euler_majorant (N : ℕ) (level : ℝ) (localWeight : ℕ → ℝ)
    (nonneg : ∀ p ∈ upperSwitchSelbergG7PrimeSupport level, 0 ≤ localWeight p) :
    (∑ n ∈ upperSwitchSelbergIndices N level, ∏ p ∈ n.primeFactors, localWeight p) ≤
      ∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + localWeight p) := by
  classical
  let points := upperSwitchSelbergIndices N level
  have factorsInj : Set.InjOn Nat.primeFactors points := by
    intro n nMem m mMem equal
    have nSquarefree := (mem_upperSwitchSelbergIndices.mp nMem).2.2.1
    have mSquarefree := (mem_upperSwitchSelbergIndices.mp mMem).2.2.1
    exact (Nat.prod_primeFactors_of_squarefree nSquarefree).symm.trans ((congrArg
      (fun factors : Finset ℕ => ∏ p ∈ factors, p) equal).trans (Nat.prod_primeFactors_of_squarefree mSquarefree))
  have imageSubset : points.image Nat.primeFactors ⊆ (upperSwitchSelbergG7PrimeSupport level).powerset := by
    intro factors included
    obtain ⟨n, member, rfl⟩ := mem_image.mp included
    exact mem_powerset.mpr (commonFrequency_index_factors_subset member)
  calc
    _ = ∑ factors ∈ points.image Nat.primeFactors, ∏ p ∈ factors, localWeight p := by rw [Finset.sum_image factorsInj]
    _ ≤ ∑ factors ∈ (upperSwitchSelbergG7PrimeSupport level).powerset, ∏ p ∈ factors, localWeight p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg imageSubset
      exact fun factors member _ => Finset.prod_nonneg (fun p pMem => nonneg p (Finset.mem_powerset.mp member pMem))
    _ = _ := (Finset.prod_one_add _).symm

private theorem commonFrequency_weight_div_pow_eq {N n : ℕ} {level : ℝ} (member : n ∈ upperSwitchSelbergIndices N level)
    (power : ℕ) : upperSwitchSelbergWeight n / (n : ℝ) ^ power =
      ∏ p ∈ n.primeFactors, 1 / (((p : ℝ) - 2) * (p : ℝ) ^ power) := by
  have squarefree := (mem_upperSwitchSelbergIndices.mp member).2.2.1
  have product : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree]
  conv_lhs => rhs; rw [product, ← Finset.prod_pow]
  rw [upperSwitchSelbergWeight, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun p _ => by rw [div_div])

/-- The two row moments in the fixed-head high-conductor sum. -/
theorem commonFrequency_selbergWeight_reciprocal_bounds (N : ℕ) (level : ℝ) :
    (∑ n ∈ upperSwitchSelbergIndices N level, upperSwitchSelbergWeight n / (n : ℝ)) ≤ exp (1 / 18) ∧
    (∑ n ∈ upperSwitchSelbergIndices N level, upperSwitchSelbergWeight n / (n : ℝ) ^ 2) ≤ exp (1 / 198) := by
  let primes := upperSwitchSelbergG7PrimeSupport level
  let term (p : ℕ) := 1 / ((p : ℝ) * ((p : ℝ) - 2))
  have sumBound := commonFrequency_prime_inverseProduct_sum_le primes (fun p member =>
    ⟨(mem_upperSwitchSelbergG7PrimeSupport.mp member).1, (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1⟩)
  have first := commonFrequency_squarefree_euler_majorant N level term (fun p member =>
    one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (commonFrequency_support_local_nonneg member)))
  have second := commonFrequency_squarefree_euler_majorant N level (fun p => term p / (p : ℝ)) (fun p member =>
    div_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (commonFrequency_support_local_nonneg member))) (Nat.cast_nonneg _))
  have termNonneg (p : ℕ) (member : p ∈ primes) : 0 ≤ term p :=
    one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (commonFrequency_support_local_nonneg member))
  constructor
  · calc
      _ = ∑ n ∈ upperSwitchSelbergIndices N level, ∏ p ∈ n.primeFactors, term p := by
        apply Finset.sum_congr rfl
        intro n member
        simpa only [pow_one, term, mul_comm ((_:ℝ) - 2) (_:ℝ)] using commonFrequency_weight_div_pow_eq member 1
      _ ≤ _ := first.trans (commonFrequency_euler_product_le term termNonneg (sumBound.trans (by norm_num)))
  · have pointwise (p : ℕ) (member : p ∈ primes) : term p / (p : ℝ) ≤ (1 / 8) * term p := by
      have above : (8 : ℝ) ≤ p := by exact_mod_cast (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1
      exact (div_le_div_of_nonneg_left (termNonneg p member) (by norm_num : (0 : ℝ) < 8) above).trans_eq (by ring)
    have summed := Finset.sum_le_sum pointwise
    rw [← Finset.mul_sum] at summed
    have secondBound := summed.trans ((mul_le_mul_of_nonneg_left sumBound (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans (by norm_num : (1 / 8 : ℝ) * 0.0359 ≤ 1 / 198))
    calc
      _ = ∑ n ∈ upperSwitchSelbergIndices N level, ∏ p ∈ n.primeFactors, term p / (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro n member
        rw [commonFrequency_weight_div_pow_eq member 2]
        apply Finset.prod_congr rfl
        intro p _
        dsimp only [term]
        rw [div_div]
        ring_nf
      _ ≤ _ := second.trans (commonFrequency_euler_product_le _
        (fun p member => div_nonneg (termNonneg p member) (Nat.cast_nonneg _)) secondBound)

#print axioms commonFrequency_selbergWeight_sum_le
#print axioms commonFrequency_selbergC_reciprocal_sum_le
#print axioms commonFrequency_selbergWeight_reciprocal_bounds

end

end ChenSections.MiddleRevised
