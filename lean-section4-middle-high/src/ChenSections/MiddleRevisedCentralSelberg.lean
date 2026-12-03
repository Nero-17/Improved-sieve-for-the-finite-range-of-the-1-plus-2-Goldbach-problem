import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The squarefree Selberg indices in R009, with the primes of `210N` deleted. -/
def upperSwitchSelbergIndices (N : ℕ) (level : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊level⌋₊).filter fun d => Squarefree d ∧ d.Coprime (210 * N)

theorem mem_upperSwitchSelbergIndices {N d : ℕ} {level : ℝ} :
    d ∈ upperSwitchSelbergIndices N level ↔
      1 ≤ d ∧ (d : ℝ) ≤ level ∧ Squarefree d ∧ d.Coprime (210 * N) := by
  classical
  rw [upperSwitchSelbergIndices, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨one, upper⟩, sf, coprime⟩
    have positive : 0 < d := one
    exact ⟨one, (Nat.le_floor_iff' positive.ne').mp upper, sf, coprime⟩
  · rintro ⟨one, upper, sf, coprime⟩
    exact ⟨⟨one, Nat.le_floor upper⟩, sf, coprime⟩

/-- The coefficient (h_d) of the revised Selberg square. -/
def upperSwitchSelbergWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2)

/-- (G_N(R)), including (G_7(R)) when `N = 1`. -/
def upperSwitchSelbergDenominator (N : ℕ) (level : ℝ) : ℝ :=
  ∑ d ∈ upperSwitchSelbergIndices N level, upperSwitchSelbergWeight d

theorem upperSwitchSelbergWeight_nonneg (d : ℕ) : 0 ≤ upperSwitchSelbergWeight d := by
  apply prod_nonneg
  intro p member
  have lower : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors member).two_le
  exact one_div_nonneg.mpr (sub_nonneg.mpr lower)

theorem upperSwitchSelbergDenominator_nonneg (N : ℕ) (level : ℝ) :
    0 ≤ upperSwitchSelbergDenominator N level :=
  sum_nonneg fun d _ => upperSwitchSelbergWeight_nonneg d

theorem upperSwitchSelbergDenominator_pos {N : ℕ} {level : ℝ} (levelLower : 1 ≤ level) :
    0 < upperSwitchSelbergDenominator N level := by
  have member : 1 ∈ upperSwitchSelbergIndices N level :=
    mem_upperSwitchSelbergIndices.mpr ⟨le_rfl, by simpa, by simp, by simp⟩
  have bound := single_le_sum (f := upperSwitchSelbergWeight)
    (fun d _ => upperSwitchSelbergWeight_nonneg d) member
  simpa [upperSwitchSelbergDenominator, upperSwitchSelbergWeight] using
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa [upperSwitchSelbergWeight] using bound)

theorem upperSwitchSelbergIndex_primeFacts {N d p : ℕ} {level : ℝ}
    (index : d ∈ upperSwitchSelbergIndices N level) (factor : p ∈ d.primeFactors) :
    p.Prime ∧ 7 < p ∧ ¬ p ∣ N ∧ (p : ℝ) ≤ level := by
  obtain ⟨one, upper, _, coprime⟩ := mem_upperSwitchSelbergIndices.mp index
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
  have excluded : ¬ p ∣ 210 * N :=
    prime.coprime_iff_not_dvd.mp (coprime.of_dvd_left divides)
  have lower : 7 < p := by
    by_contra! small
    have check : ∀ q ∈ Icc 2 7, Nat.Prime q → q ∣ 210 := by decide
    exact excluded (dvd_mul_of_dvd_left (check p (mem_Icc.mpr ⟨prime.two_le, small⟩) prime) N)
  have factorUpper : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd one divides
  exact ⟨prime, lower, fun dividesN => excluded (dvd_mul_of_dvd_right dividesN 210),
    factorUpper.trans upper⟩

private theorem upperSwitchSelbergWeight_mul_prime {p d : ℕ} (prime : p.Prime)
    (squarefree : Squarefree (p * d)) :
    upperSwitchSelbergWeight (p * d) = (1 / ((p : ℝ) - 2)) * upperSwitchSelbergWeight d := by
  have dNonzero : d ≠ 0 := by
    intro zero
    simp [zero] at squarefree
  have coprime : p.Coprime d := Nat.coprime_of_squarefree_mul squarefree
  have missing : p ∉ d.primeFactors :=
    fun member => (prime.coprime_iff_not_dvd.mp coprime) (Nat.dvd_of_mem_primeFactors member)
  unfold upperSwitchSelbergWeight
  rw [Nat.primeFactors_mul prime.ne_zero dNonzero, prime.primeFactors,
    singleton_union, prod_insert missing]

/-- Dividing each index divisible by the deleted prime is injective. Its image
belongs to the denominator in which that prime is excluded. -/
theorem upperSwitchSelbergDeletedMass_le {N p : ℕ} {level : ℝ} (prime : p.Prime) :
    (∑ d ∈ (upperSwitchSelbergIndices N level).filter (p ∣ ·), upperSwitchSelbergWeight d) ≤
      (1 / ((p : ℝ) - 2)) * upperSwitchSelbergDenominator (N * p) level := by
  classical
  let deleted := (upperSwitchSelbergIndices N level).filter (p ∣ ·)
  have inj : Set.InjOn (fun d : ℕ => d / p) deleted := by
    intro d hd e he equal
    change d / p = e / p at equal
    have hdvd := (mem_filter.mp hd).2
    have hevd := (mem_filter.mp he).2
    calc
      d = p * (d / p) := (Nat.mul_div_cancel' hdvd).symm
      _ = p * (e / p) := by rw [equal]
      _ = e := Nat.mul_div_cancel' hevd
  have subset : deleted.image (fun d => d / p) ⊆ upperSwitchSelbergIndices (N * p) level := by
    intro e member
    obtain ⟨d, deletedMember, rfl⟩ := mem_image.mp member
    obtain ⟨index, divides⟩ := mem_filter.mp deletedMember
    obtain ⟨one, upper, squarefree, coprime⟩ := mem_upperSwitchSelbergIndices.mp index
    have factorization : p * (d / p) = d := Nat.mul_div_cancel' divides
    have squarefreeProduct : Squarefree (p * (d / p)) := by rwa [factorization]
    have coprimePrime : (d / p).Coprime p := (Nat.coprime_of_squarefree_mul squarefreeProduct).symm
    have cofactorDvd : d / p ∣ d := ⟨p, by rw [mul_comm, factorization]⟩
    have cofactorPositive : 1 ≤ d / p := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro cofactorZero
      rw [cofactorZero, mul_zero] at factorization
      omega
    have cofactorUpper : ((d / p : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d p
    apply mem_upperSwitchSelbergIndices.mpr
    refine ⟨cofactorPositive, cofactorUpper.trans upper,
      (Nat.squarefree_mul coprimePrime.symm).mp squarefreeProduct |>.2, ?_⟩
    rw [← mul_assoc]
    exact Nat.coprime_mul_iff_right.mpr ⟨coprime.of_dvd_left cofactorDvd, coprimePrime⟩
  have coefficient : 0 ≤ 1 / ((p : ℝ) - 2) := by
    have lower : (2 : ℝ) ≤ p := by exact_mod_cast prime.two_le
    exact one_div_nonneg.mpr (sub_nonneg.mpr lower)
  change (∑ d ∈ deleted, upperSwitchSelbergWeight d) ≤ _
  calc
    _ = ∑ d ∈ deleted, (1 / ((p : ℝ) - 2)) * upperSwitchSelbergWeight (d / p) := by
      apply sum_congr rfl
      intro d member
      obtain ⟨index, divides⟩ := mem_filter.mp member
      have sf := (mem_upperSwitchSelbergIndices.mp index).2.2.1
      have factorization : p * (d / p) = d := Nat.mul_div_cancel' divides
      have sfProduct : Squarefree (p * (d / p)) := by rwa [factorization]
      exact (congrArg upperSwitchSelbergWeight factorization.symm).trans
        (upperSwitchSelbergWeight_mul_prime prime sfProduct)
    _ = ∑ e ∈ deleted.image (fun d => d / p), (1 / ((p : ℝ) - 2)) * upperSwitchSelbergWeight e := by
      rw [sum_image inj]
    _ ≤ _ := by
      rw [upperSwitchSelbergDenominator, mul_sum]
      exact sum_le_sum_of_subset_of_nonneg subset
        (fun d _ _ => mul_nonneg coefficient (upperSwitchSelbergWeight_nonneg d))

theorem upperSwitchSelbergDenominator_mul_le (N p : ℕ) (level : ℝ) :
    upperSwitchSelbergDenominator (N * p) level ≤ upperSwitchSelbergDenominator N level := by
  apply sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => upperSwitchSelbergWeight_nonneg d)
  intro d member
  obtain ⟨one, upper, sf, coprime⟩ := mem_upperSwitchSelbergIndices.mp member
  have coprimeProduct : d.Coprime (210 * N * p) := by simpa only [mul_assoc] using coprime
  exact mem_upperSwitchSelbergIndices.mpr
    ⟨one, upper, sf, (Nat.coprime_mul_iff_right.mp coprimeProduct).1⟩

/-- Adjoining one prime to the forbidden modulus costs at most (1+h_p). -/
theorem upperSwitchSelbergDenominator_le_adjoin {N p : ℕ} {level : ℝ} (prime : p.Prime) :
    upperSwitchSelbergDenominator N level ≤
      (1 + 1 / ((p : ℝ) - 2)) * upperSwitchSelbergDenominator (N * p) level := by
  classical
  have kept : (upperSwitchSelbergIndices N level).filter (fun d => ¬ p ∣ d) =
      upperSwitchSelbergIndices (N * p) level := by
    ext d
    have coprimePrime : d.Coprime p ↔ ¬ p ∣ d :=
      Nat.coprime_comm.trans prime.coprime_iff_not_dvd
    simp only [mem_filter, mem_upperSwitchSelbergIndices, ← mul_assoc,
      Nat.coprime_mul_iff_right, coprimePrime]
    tauto
  have deletion := upperSwitchSelbergDeletedMass_le (N := N) (level := level) prime
  unfold upperSwitchSelbergDenominator at deletion ⊢
  rw [← sum_filter_add_sum_filter_not (s := upperSwitchSelbergIndices N level) (p ∣ ·)
    upperSwitchSelbergWeight, kept, add_mul, one_mul]
  linarith only [deletion]

#print axioms upperSwitchSelbergDeletedMass_le
#print axioms upperSwitchSelbergDenominator_le_adjoin

end

end ChenSections.MiddleRevised
