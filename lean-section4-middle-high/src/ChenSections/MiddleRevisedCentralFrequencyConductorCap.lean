import ChenSections.MiddleRevisedCentralFrequencyEuler

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

private def commonFrequencyConductorCapPrimes : Finset ℕ := (Ioo 7 31).filter Nat.Prime

private def commonFrequencyConductorCapTerm (p : ℕ) : ℚ :=
  (1 + 1 / ((p : ℚ) - 2)) ^ (100 : ℕ) / (p : ℚ)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem commonFrequency_conductorCap_certificate :
    (∀ p ∈ commonFrequencyConductorCapPrimes, (1 : ℚ) ≤ commonFrequencyConductorCapTerm p) ∧
    (∏ p ∈ commonFrequencyConductorCapPrimes, commonFrequencyConductorCapTerm p) ≤ (1.252 : ℚ) ^ (100 : ℕ) := by
  decide +kernel

/-- The uniform factor bound `K_R` on the actual squarefree primitive coefficients. -/
theorem commonFrequency_selbergC_le_conductor_cap {N n : ℕ} {R : ℝ} (member : n ∈ upperSwitchSelbergIndices N R) :
    commonFrequencySelbergC n ≤ 1.252 * R ^ (1 / 100 : ℝ) := by
  let localFactor (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) - 2)
  let inflation (p : ℕ) : ℝ := (localFactor p) ^ (100 : ℕ) / (p : ℝ)
  let small := n.primeFactors.filter (· < 31)
  have squarefree := (mem_upperSwitchSelbergIndices.mp member).2.2.1
  have nPos : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_upperSwitchSelbergIndices.mp member).1
  have RPos := nPos.trans_le (mem_upperSwitchSelbergIndices.mp member).2.1
  have inclusion : small ⊆ commonFrequencyConductorCapPrimes := by
    intro p included
    obtain ⟨primeFactor, below⟩ := mem_filter.mp included
    obtain ⟨prime, above, _, _⟩ := upperSwitchSelbergIndex_primeFacts member primeFactor
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨above, below⟩, prime⟩
  have inflationGeOne (p : ℕ) (included : p ∈ commonFrequencyConductorCapPrimes) : 1 ≤ inflation p := by
    have casted := (Rat.cast_le (K := ℝ)).mpr (commonFrequency_conductorCap_certificate.1 p included)
    simpa [inflation, localFactor, commonFrequencyConductorCapTerm] using casted
  have inflationCap : (∏ p ∈ small, inflation p) ≤ (1.252 : ℝ) ^ (100 : ℕ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr commonFrequency_conductorCap_certificate.2
    have full : (∏ p ∈ commonFrequencyConductorCapPrimes, inflation p) ≤ (1.252 : ℝ) ^ (100 : ℕ) := by
      push_cast [commonFrequencyConductorCapTerm] at casted
      simpa only [inflation, localFactor] using casted
    have remaining : 1 ≤ ∏ p ∈ commonFrequencyConductorCapPrimes \ small, inflation p := by
      simpa using (Finset.prod_le_prod₀ (s := commonFrequencyConductorCapPrimes \ small)
        (f := fun _ => (1 : ℝ)) (g := inflation) (fun _ _ => zero_le_one)
        (fun p included => inflationGeOne p (mem_sdiff.mp included).1))
    have smallNonneg : 0 ≤ ∏ p ∈ small, inflation p := Finset.prod_nonneg
      (fun p included => zero_le_one.trans (inflationGeOne p (inclusion included)))
    calc
      _ ≤ (∏ p ∈ commonFrequencyConductorCapPrimes \ small, inflation p) * ∏ p ∈ small, inflation p :=
        le_mul_of_one_le_left smallNonneg remaining
      _ = (∏ p ∈ commonFrequencyConductorCapPrimes, inflation p) := Finset.prod_sdiff inclusion
      _ ≤ _ := full
  have localPos (p : ℕ) (factor : p ∈ n.primeFactors) : 0 < localFactor p := by
    have above : (7 : ℝ) < p := by exact_mod_cast (upperSwitchSelbergIndex_primeFacts member factor).2.1
    dsimp [localFactor]
    exact add_pos_of_pos_of_nonneg zero_lt_one (one_div_nonneg.mpr (by linarith only [above]))
  have pointwise (p : ℕ) (factor : p ∈ n.primeFactors) :
      (localFactor p) ^ (100 : ℕ) ≤ (p : ℝ) * (if p < 31 then inflation p else 1) := by
    by_cases smaller : p < 31
    · rw [ite_eq_left smaller]
      dsimp only [inflation]
      field_simp [(Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors factor).pos : (0 : ℝ) < p).ne']
      exact le_rfl
    · rw [ite_eq_right smaller, mul_one]
      have larger : (31 : ℝ) ≤ p := by exact_mod_cast (le_of_not_gt smaller)
      have comparison : localFactor p ≤ 30 / 29 := by
        dsimp only [localFactor]
        have reciprocal : 1 / ((p : ℝ) - 2) ≤ (1 : ℝ) / 29 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [larger])
        linarith only [reciprocal]
      exact (pow_le_pow_left₀ (localPos p factor).le comparison 100).trans ((by norm_num : (30 / 29 : ℝ) ^ 100 ≤ 31).trans larger)
  have bound : commonFrequencySelbergC n ^ (100 : ℕ) ≤ (n : ℝ) * (1.252 : ℝ) ^ (100 : ℕ) := by
    rw [commonFrequency_selbergC_eq_product member, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) * (if p < 31 then inflation p else 1) :=
        Finset.prod_le_prod₀ (fun p factor => pow_nonneg (localPos p factor).le 100) pointwise
      _ = (n : ℝ) * ∏ p ∈ small, inflation p := by
        rw [Finset.prod_mul_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree, ← Finset.prod_filter]
      _ ≤ _ := mul_le_mul_of_nonneg_left inflationCap nPos.le
  have powerIdentity : (1.252 * R ^ (1 / 100 : ℝ)) ^ (100 : ℕ) = (R : ℝ) * (1.252 : ℝ) ^ (100 : ℕ) := by
    have levelPower : (R ^ (1 / 100 : ℝ)) ^ (100 : ℕ) = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul RPos.le]
      norm_num
    rw [mul_pow, levelPower, mul_comm]
  apply (pow_le_pow_iff_left₀ (commonFrequency_selbergC_nonneg n) (by positivity) (by decide : (100 : ℕ) ≠ 0)).mp
  rw [powerIdentity]
  exact bound.trans (mul_le_mul_of_nonneg_right (mem_upperSwitchSelbergIndices.mp member).2.1 (by positivity))

theorem commonFrequency_selbergWeight_totient_cap {N n : ℕ} {R : ℝ} (member : n ∈ upperSwitchSelbergIndices N R) :
    upperSwitchSelbergWeight n ≤ (1.252 * R ^ (1 / 100 : ℝ)) / (n.totient : ℝ) := by
  have totientPos : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_upperSwitchSelbergIndices.mp member).1)
  exact (le_div_iff₀ totientPos).mpr (commonFrequency_selbergC_le_conductor_cap member)

#print axioms commonFrequency_selbergC_le_conductor_cap
#print axioms commonFrequency_selbergWeight_totient_cap

end

end ChenSections.MiddleRevised
