import ChenSections.MiddleRevisedCentralSelbergG7ErrorTail
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Finset Real ChenSections.SectionFour.Directed

noncomputable section

/-- The coefficient `c_d` appearing after one primitive family is counted. -/
def commonFrequencySelbergC (d : ℕ) : ℝ := upperSwitchSelbergWeight d * (d.totient : ℝ)

theorem commonFrequency_selbergC_nonneg (d : ℕ) : 0 ≤ commonFrequencySelbergC d :=
  mul_nonneg (upperSwitchSelbergWeight_nonneg d) (Nat.cast_nonneg _)

private theorem commonFrequency_totient_eq_prod {n : ℕ} (squarefree : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  have totient := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree squarefree] at totient
  have natural : n.totient = ∏ p ∈ n.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero squarefree.ne_zero) (by simpa [mul_comm] using totient)
  rw [natural, Nat.cast_prod]
  exact Finset.prod_congr rfl (fun p member => by
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors member).one_le, Nat.cast_one])

theorem commonFrequency_selbergC_eq_product {N n : ℕ} {level : ℝ} (indexed : n ∈ upperSwitchSelbergIndices N level) :
    commonFrequencySelbergC n = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2)) := by
  rw [commonFrequencySelbergC, upperSwitchSelbergWeight,
    commonFrequency_totient_eq_prod (mem_upperSwitchSelbergIndices.mp indexed).2.2.1, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p member
  have above : (7 : ℝ) < p := by exact_mod_cast (upperSwitchSelbergIndex_primeFacts indexed member).2.1
  field_simp [(show (p : ℝ) - 2 ≠ 0 by linarith only [above])]
  ring

theorem commonFrequency_self_mul_selbergWeight_eq_product {N n : ℕ} {level : ℝ}
    (indexed : n ∈ upperSwitchSelbergIndices N level) :
    (n : ℝ) * upperSwitchSelbergWeight n = ∏ p ∈ n.primeFactors, (1 + 2 / ((p : ℝ) - 2)) := by
  have squarefree := (mem_upperSwitchSelbergIndices.mp indexed).2.2.1
  have product : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree]
  rw [upperSwitchSelbergWeight]
  conv_lhs => lhs; rw [product]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p member
  have above : (7 : ℝ) < p := by exact_mod_cast (upperSwitchSelbergIndex_primeFacts indexed member).2.1
  field_simp [(show (p : ℝ) - 2 ≠ 0 by linarith only [above])]
  ring

private def commonFrequencyDensityHead : Finset ℕ := (Icc 8 179).filter Nat.Prime

private def commonFrequencyDensityNumerator (p : ℕ) : ℕ :=
  (100000000 + p * (p - 2) - 1) / (p * (p - 2))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem commonFrequency_densityHead_certificate :
    (∀ p ∈ commonFrequencyDensityHead, 100000000 ≤ commonFrequencyDensityNumerator p * (p * (p - 2))) ∧
    (∑ p ∈ commonFrequencyDensityHead, commonFrequencyDensityNumerator p) ≤ 3408400 := by
  decide +kernel

private theorem commonFrequency_density_head_le :
    (∑ p ∈ commonFrequencyDensityHead, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 0.034084 := by
  calc
    _ ≤ ∑ p ∈ commonFrequencyDensityHead, (commonFrequencyDensityNumerator p : ℝ) / 100000000 := by
      apply Finset.sum_le_sum
      intro p member
      have aboveNat := (mem_Icc.mp (mem_filter.mp member).1).1
      have above : (8 : ℝ) ≤ p := by exact_mod_cast aboveNat
      have denomPos : 0 < (p : ℝ) - 2 := by linarith only [above]
      have pPos : 0 < (p : ℝ) := by linarith only [above]
      have certificate := (Nat.cast_le (α := ℝ)).mpr (commonFrequency_densityHead_certificate.1 p member)
      push_cast [Nat.cast_sub (by omega : 2 ≤ p)] at certificate
      exact (div_le_div_iff₀ (mul_pos pPos denomPos) (by norm_num)).mpr (by linarith only [certificate])
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
      rw [show (0.034084 : ℝ) * 100000000 = 3408400 by norm_num]
      exact_mod_cast commonFrequency_densityHead_certificate.2

/-- The prime sum needed for all the upper conductor Euler factors. -/
theorem commonFrequency_prime_inverseProduct_sum_le (primes : Finset ℕ)
    (facts : ∀ p ∈ primes, p.Prime ∧ 7 < p) :
    (∑ p ∈ primes, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 0.0359 := by
  let term (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 2))
  have headIncluded : primes.filter (· ≤ 179) ⊆ commonFrequencyDensityHead := by
    intro p member
    obtain ⟨primeMember, below⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(facts p primeMember).2, below⟩, (facts p primeMember).1⟩
  have head := (Finset.sum_le_sum_of_subset_of_nonneg (f := term) headIncluded (fun p member _ => by
    have above : (8 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp member).1).1
    exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith only [above])))).trans
    commonFrequency_density_head_le
  have tail := upperSwitchSelberg_inverseProduct_tail_le (primes := primes.filter (fun p => ¬ p ≤ 179))
    (fun p member => ⟨(facts p (mem_filter.mp member).1).1, lt_of_not_ge (mem_filter.mp member).2⟩)
  change (∑ p ∈ primes, term p) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not primes (· ≤ 179) term]
  change (∑ p ∈ primes.filter (fun p => ¬ p ≤ 179), term p) ≤ 0.001748 at tail
  linarith only [head, tail]

theorem commonFrequency_euler_product_le {primes : Finset ℕ} (localWeight : ℕ → ℝ) {sumUpper : ℝ}
    (nonneg : ∀ p ∈ primes, 0 ≤ localWeight p) (bound : (∑ p ∈ primes, localWeight p) ≤ sumUpper) :
    (∏ p ∈ primes, (1 + localWeight p)) ≤ exp sumUpper := by
  calc
    _ ≤ ∏ p ∈ primes, exp (localWeight p) := Finset.prod_le_prod₀
      (fun p member => by linarith only [nonneg p member]) (fun p _ => by linarith only [add_one_le_exp (localWeight p)])
    _ = exp (∑ p ∈ primes, localWeight p) := (exp_sum _ _).symm
    _ ≤ _ := exp_le_exp.mpr bound

/-- The finite Euler expansion fits the manuscript's density coefficient. -/
theorem commonFrequency_euler_density_le (primes : Finset ℕ) (facts : ∀ p ∈ primes, p.Prime ∧ 7 < p) :
    (8 / 35) * ∏ p ∈ primes, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 0.237 := by
  have bound := commonFrequency_euler_product_le (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
    (fun p member => by
      have above : (7 : ℝ) < p := by exact_mod_cast (facts p member).2
      exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith only [above])))
    (commonFrequency_prime_inverseProduct_sum_le primes facts)
  have logLower : (0.0359 : ℝ) ≤ log 1.036875 := by
    let enclosure := logRational (1.036875 : ℚ)
    have valid : enclosure.valid = true := by decide +kernel
    have lower := ((Rat.cast_le (K := ℝ)).mpr (show (0.0359 : ℚ) ≤ enclosure.lo by decide +kernel)).trans
      (enclosure.sound valid).1
    simpa using lower
  have exponential : exp (0.0359 : ℝ) ≤ 1.036875 := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 1.036875)]
    exact exp_le_exp.mpr logLower
  exact (mul_le_mul_of_nonneg_left (bound.trans exponential) (by norm_num : (0 : ℝ) ≤ 8 / 35)).trans
    (by norm_num)

#print axioms commonFrequency_selbergC_eq_product
#print axioms commonFrequency_self_mul_selbergWeight_eq_product
#print axioms commonFrequency_euler_density_le

end

end ChenSections.MiddleRevised
