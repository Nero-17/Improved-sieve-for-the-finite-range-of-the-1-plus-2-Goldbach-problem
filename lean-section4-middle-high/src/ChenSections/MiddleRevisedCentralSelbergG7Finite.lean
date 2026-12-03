import ChenSections.MiddleRevisedCentralSelbergG7Factors

namespace ChenSections.MiddleRevised

open Finset

noncomputable section

/-- The primes that can occur in the finite convolution at level R. -/
def upperSwitchSelbergG7PrimeSupport (level : ℝ) : Finset ℕ :=
  (Icc 8 ⌊level⌋₊).filter Nat.Prime

theorem mem_upperSwitchSelbergG7PrimeSupport {level : ℝ} {p : ℕ} :
    p ∈ upperSwitchSelbergG7PrimeSupport level ↔ p.Prime ∧ 7 < p ∧ (p : ℝ) ≤ level := by
  rw [upperSwitchSelbergG7PrimeSupport, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨above, below⟩, prime⟩
    exact ⟨prime, above, (Nat.le_floor_iff' prime.ne_zero).mp below⟩
  · rintro ⟨prime, above, below⟩
    exact ⟨⟨above, Nat.le_floor below⟩, prime⟩

/-- Every correction contributing at level R divides this product of squares. -/
def upperSwitchSelbergG7SupportModulus (level : ℝ) : ℕ :=
  ∏ p ∈ upperSwitchSelbergG7PrimeSupport level, p ^ 2

theorem upperSwitchSelbergG7SupportModulus_pos (level : ℝ) :
    0 < upperSwitchSelbergG7SupportModulus level :=
  prod_pos fun _ member => pow_pos (mem_upperSwitchSelbergG7PrimeSupport.mp member).1.pos _

private theorem selbergG7Correction_dvd_support {d : ℕ} {level : ℝ} (dPositive : 0 < d)
    (dBound : (d : ℝ) ≤ level) (nonzero : upperSwitchSelbergG7Correction d ≠ 0) :
    d ∣ upperSwitchSelbergG7SupportModulus level := by
  have modulusNonzero := (upperSwitchSelbergG7SupportModulus_pos level).ne'
  apply (Nat.factorization_prime_le_iff_dvd dPositive.ne' modulusNonzero).mp
  intro p prime
  by_cases noFactor : d.factorization p = 0
  · rw [noFactor]
    exact Nat.zero_le _
  have pMember : p ∈ d.primeFactors := Finsupp.mem_support_iff.mpr noFactor
  have factorization := upperSwitchSelbergG7Correction_multiplicative.multiplicative_factorization
    upperSwitchSelbergG7Correction dPositive.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at factorization
  have productNonzero : (∏ q ∈ d.primeFactors,
      upperSwitchSelbergG7Correction (q ^ d.factorization q)) ≠ 0 := by rwa [← factorization]
  have localNonzero := prod_ne_zero_iff.mp productNonzero p pMember
  obtain ⟨power, exponent⟩ := Nat.exists_eq_succ_of_ne_zero noFactor
  rw [exponent] at localNonzero
  change upperSwitchSelbergG7Correction (p ^ (power + 1)) ≠ 0 at localNonzero
  rw [upperSwitchSelbergG7Correction_prime_pow prime] at localNonzero
  have good : 7 < p := by
    by_contra notGood
    rw [ite_eq_right notGood] at localNonzero
    exact localNonzero rfl
  have exponentBound : d.factorization p ≤ 2 := by
    by_contra! tooLarge
    have positivePower : power ≠ 0 := by omega
    have notOne : power ≠ 1 := by omega
    rw [ite_eq_left good, ite_eq_right positivePower, ite_eq_right notOne] at localNonzero
    exact localNonzero rfl
  have factorBound : (p : ℝ) ≤ level := by
    have natural := Nat.le_of_dvd dPositive (Nat.dvd_of_mem_primeFactors pMember)
    exact (Nat.cast_le.mpr natural).trans dBound
  have supportMember := mem_upperSwitchSelbergG7PrimeSupport.mpr ⟨prime, good, factorBound⟩
  have squareDivides : p ^ 2 ∣ upperSwitchSelbergG7SupportModulus level :=
    dvd_prod_of_mem (fun q => q ^ 2) supportMember
  exact exponentBound.trans ((prime.pow_dvd_iff_le_factorization modulusNonzero).mp squareDivides)

/-- One may sum over all divisors of the finite support modulus. The terms
with d larger than the level have an empty harmonic sum. -/
theorem upperSwitchSelbergG7_eq_finiteEulerConvolution {level : ℝ} (levelNonnegative : 0 ≤ level) :
    upperSwitchSelbergDenominator 1 level =
      ∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors,
        upperSwitchSelbergG7Correction d * upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ)) := by
  classical
  let indices := Icc 1 ⌊level⌋₊
  let support := (upperSwitchSelbergG7SupportModulus level).divisors
  rw [upperSwitchSelbergG7_eq_harmonicConvolution levelNonnegative]
  calc
    (∑ d ∈ indices, upperSwitchSelbergG7Correction d * upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ))) =
        ∑ d ∈ indices ∩ support, upperSwitchSelbergG7Correction d *
          upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ)) := by
      symm
      apply sum_subset inter_subset_left
      intro d member outside
      have noSupport : d ∉ support := fun inside => outside (mem_inter.mpr ⟨member, inside⟩)
      have correctionZero : upperSwitchSelbergG7Correction d = 0 := by
        by_contra nonzero
        obtain ⟨one, upper⟩ := mem_Icc.mp member
        have positive : 0 < d := one
        have upperCast : (d : ℝ) ≤ level := (Nat.le_floor_iff' positive.ne').mp upper
        apply noSupport
        exact Nat.mem_divisors.mpr ⟨selbergG7Correction_dvd_support positive upperCast nonzero,
          (upperSwitchSelbergG7SupportModulus_pos level).ne'⟩
      rw [correctionZero, zero_mul]
    _ = _ := by
      apply sum_subset inter_subset_right
      intro d member outside
      have positive := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors member)
        (upperSwitchSelbergG7SupportModulus_pos level)
      have above : level < (d : ℝ) := by
        by_contra! below
        exact outside (mem_inter.mpr ⟨mem_Icc.mpr ⟨positive, Nat.le_floor below⟩, member⟩)
      have floorZero : ⌊level / (d : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr ((div_lt_one (Nat.cast_pos.mpr positive)).mpr above)
      simp [upperSwitchSelbergCoprimeHarmonic, floorZero]

/-- Multiplicative summands factor across the finite Euler support exactly. -/
theorem upperSwitchSelbergG7_sum_divisors {f : ArithmeticFunction ℝ}
    (multiplicative : f.IsMultiplicative) (level : ℝ) :
    (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors, f d) =
      ∏ p ∈ upperSwitchSelbergG7PrimeSupport level, ∑ power ∈ range 3, f (p ^ power) := by
  have coprimeSquares :
      ((upperSwitchSelbergG7PrimeSupport level : Finset ℕ) : Set ℕ).Pairwise
        (fun p q => (p ^ 2).Coprime (q ^ 2)) := by
    intro p hp q hq different
    rw [Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)),
      Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ))]
    exact (Nat.coprime_primes (mem_upperSwitchSelbergG7PrimeSupport.mp hp).1
      (mem_upperSwitchSelbergG7PrimeSupport.mp hq).1).mpr different
  rw [← ArithmeticFunction.coe_zeta_mul_apply, upperSwitchSelbergG7SupportModulus]
  rw [(ArithmeticFunction.isMultiplicative_zeta.natCast.mul multiplicative).map_prod
    (fun p : ℕ => p ^ 2) _ coprimeSquares]
  apply prod_congr rfl
  intro p member
  rw [ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow (mem_upperSwitchSelbergG7PrimeSupport.mp member).1]

/-- The total signed mass of the truncated Euler correction. -/
theorem upperSwitchSelbergG7_correctionMass (level : ℝ) :
    (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors, upperSwitchSelbergG7Correction d) =
      ∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
  rw [upperSwitchSelbergG7_sum_divisors upperSwitchSelbergG7Correction_multiplicative]
  apply prod_congr rfl
  intro p member
  obtain ⟨prime, good, _⟩ := mem_upperSwitchSelbergG7PrimeSupport.mp member
  have first : upperSwitchSelbergG7Correction p =
      2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    simpa [good] using upperSwitchSelbergG7Correction_prime_pow prime 0
  have second : upperSwitchSelbergG7Correction (p ^ 2) =
      -1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    simpa [good] using upperSwitchSelbergG7Correction_prime_pow prime 1
  simp only [sum_range_succ, Nat.reduceAdd, sum_range_zero, pow_zero, pow_one,
    upperSwitchSelbergG7Correction_multiplicative.map_one, first, second]
  ring

#print axioms upperSwitchSelbergG7_eq_finiteEulerConvolution
#print axioms upperSwitchSelbergG7_correctionMass

end

end ChenSections.MiddleRevised
