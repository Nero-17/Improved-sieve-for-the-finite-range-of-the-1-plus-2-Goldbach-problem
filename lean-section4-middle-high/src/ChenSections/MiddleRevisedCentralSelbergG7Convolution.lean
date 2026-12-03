import ChenSections.MiddleRevisedCentralSelberg
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace ChenSections.MiddleRevised

open Finset

noncomputable section

/-- The harmonic coefficient on the reduced residue classes modulo 210. -/
def upperSwitchSelbergHarmonicCoefficient : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime 210 then (n : ℝ)⁻¹ else 0, by norm_num⟩

/-- The coefficient of the actual squarefree sum with the head 210 removed. -/
def upperSwitchSelbergG7Coefficient : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if Squarefree n ∧ n.Coprime 210 then upperSwitchSelbergWeight n else 0,
    by simp⟩

@[simp] theorem upperSwitchSelbergHarmonicCoefficient_apply (n : ℕ) :
    upperSwitchSelbergHarmonicCoefficient n = if n.Coprime 210 then (n : ℝ)⁻¹ else 0 := rfl

theorem upperSwitchSelbergG7Coefficient_apply (n : ℕ) :
    upperSwitchSelbergG7Coefficient n = if Squarefree n ∧ n.Coprime 210
      then upperSwitchSelbergWeight n else 0 := by
  classical
  rfl

theorem upperSwitchSelbergHarmonicCoefficient_mul (first second : ℕ) :
    upperSwitchSelbergHarmonicCoefficient (first * second) =
      upperSwitchSelbergHarmonicCoefficient first * upperSwitchSelbergHarmonicCoefficient second := by
  simp only [upperSwitchSelbergHarmonicCoefficient_apply, Nat.coprime_mul_iff_left, Nat.cast_mul]
  by_cases firstCoprime : first.Coprime 210
  · by_cases secondCoprime : second.Coprime 210
    · rw [ite_eq_left ⟨firstCoprime, secondCoprime⟩, ite_eq_left firstCoprime,
        ite_eq_left secondCoprime, mul_inv_rev, mul_comm]
    · rw [ite_eq_right (fun both => secondCoprime both.2), ite_eq_right secondCoprime, mul_zero]
  · rw [ite_eq_right (fun both => firstCoprime both.1), ite_eq_right firstCoprime, zero_mul]

theorem upperSwitchSelbergHarmonicCoefficient_multiplicative :
    upperSwitchSelbergHarmonicCoefficient.IsMultiplicative :=
  ⟨by simp, fun {_ _} _ => upperSwitchSelbergHarmonicCoefficient_mul _ _⟩

theorem upperSwitchSelbergG7Coefficient_multiplicative :
    upperSwitchSelbergG7Coefficient.IsMultiplicative := by
  classical
  refine ⟨by simp [upperSwitchSelbergG7Coefficient_apply, upperSwitchSelbergWeight], ?_⟩
  intro first second coprime
  have productSupport : (Squarefree (first * second) ∧ (first * second).Coprime 210) ↔
      (Squarefree first ∧ first.Coprime 210) ∧ (Squarefree second ∧ second.Coprime 210) := by
    rw [Nat.squarefree_mul coprime, Nat.coprime_mul_iff_left]
    tauto
  simp only [upperSwitchSelbergG7Coefficient_apply, productSupport]
  by_cases firstSupport : Squarefree first ∧ first.Coprime 210
  · by_cases secondSupport : Squarefree second ∧ second.Coprime 210
    · rw [ite_eq_left ⟨firstSupport, secondSupport⟩, ite_eq_left firstSupport, ite_eq_left secondSupport]
      have disjoint : Disjoint first.primeFactors second.primeFactors := by
        apply disjoint_left.mpr
        intro p inFirst inSecond
        have prime := Nat.prime_of_mem_primeFactors inFirst
        exact (prime.coprime_iff_not_dvd.mp (coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors inFirst)))
          (Nat.dvd_of_mem_primeFactors inSecond)
      unfold upperSwitchSelbergWeight
      rw [Nat.primeFactors_mul firstSupport.1.ne_zero secondSupport.1.ne_zero, prod_union disjoint]
    · rw [ite_eq_right (fun both => secondSupport both.2), ite_eq_right secondSupport, mul_zero]
  · rw [ite_eq_right (fun both => firstSupport both.1), ite_eq_right firstSupport, zero_mul]

/-- The signed arithmetic coefficient of the convolution by the harmonic series
over the classes coprime to 210. -/
def upperSwitchSelbergG7Correction : ArithmeticFunction ℝ :=
  upperSwitchSelbergG7Coefficient *
    upperSwitchSelbergHarmonicCoefficient.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

theorem upperSwitchSelbergG7Correction_multiplicative :
    upperSwitchSelbergG7Correction.IsMultiplicative :=
  upperSwitchSelbergG7Coefficient_multiplicative.mul
    (upperSwitchSelbergHarmonicCoefficient_multiplicative.pmul
      ArithmeticFunction.isMultiplicative_moebius.intCast)

private theorem harmonicCoefficient_mul_moebius :
    upperSwitchSelbergHarmonicCoefficient *
        upperSwitchSelbergHarmonicCoefficient.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = 1 := by
  have convolution :
      upperSwitchSelbergHarmonicCoefficient *
          upperSwitchSelbergHarmonicCoefficient.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℝ) =
        upperSwitchSelbergHarmonicCoefficient.pmul
          (ArithmeticFunction.zeta * ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
    ext n
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.pmul_apply, mul_sum]
    apply sum_congr rfl
    intro pair member
    obtain ⟨product, nonzero⟩ := Nat.mem_divisorsAntidiagonal.mp member
    have firstNonzero : pair.1 ≠ 0 := by
      intro zero
      rw [zero, zero_mul] at product
      exact nonzero product.symm
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne firstNonzero, Nat.cast_one,
      one_mul, ← mul_assoc, ← upperSwitchSelbergHarmonicCoefficient_mul, product]
  rw [convolution, ArithmeticFunction.coe_zeta_mul_coe_moebius]
  ext n
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.one_apply]
  split_ifs <;> simp_all

/-- Multiplying back by the harmonic series recovers exactly the Selberg arithmetic function. -/
theorem upperSwitchSelbergG7Correction_mul_harmonic :
    upperSwitchSelbergG7Correction * upperSwitchSelbergHarmonicCoefficient =
      upperSwitchSelbergG7Coefficient := by
  rw [upperSwitchSelbergG7Correction, mul_assoc,
    mul_comm _ upperSwitchSelbergHarmonicCoefficient, harmonicCoefficient_mul_moebius, mul_one]

/-- The harmonic sum on integers coprime to 210, with a closed real cutoff. -/
def upperSwitchSelbergCoprimeHarmonic (bound : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊bound⌋₊, upperSwitchSelbergHarmonicCoefficient n

theorem upperSwitchSelbergG7_eq_sum_coefficient (level : ℝ) :
    upperSwitchSelbergDenominator 1 level =
      ∑ n ∈ Icc 1 ⌊level⌋₊, upperSwitchSelbergG7Coefficient n := by
  classical
  unfold upperSwitchSelbergDenominator upperSwitchSelbergIndices
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  simp [upperSwitchSelbergG7Coefficient_apply]

/-- The actual squarefree denominator (G_7(R)) is the finite convolution
of the signed correction with the harmonic sum on the units modulo 210. -/
theorem upperSwitchSelbergG7_eq_harmonicConvolution {level : ℝ} (levelNonnegative : 0 ≤ level) :
    upperSwitchSelbergDenominator 1 level =
      ∑ d ∈ Icc 1 ⌊level⌋₊, upperSwitchSelbergG7Correction d *
        upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ)) := by
  classical
  let indices := Icc 1 ⌊level⌋₊
  let pairs := indices ×ˢ indices
  have divisors_eq {n : ℕ} (member : n ∈ indices) :
      n.divisorsAntidiagonal = pairs.filter (fun pair => pair.1 * pair.2 = n) := by
    have lower := (mem_Icc.mp member).1
    have upper := (mem_Icc.mp member).2
    ext pair
    obtain ⟨first, second⟩ := pair
    simp only [Nat.mem_divisorsAntidiagonal, pairs, mem_filter]
    constructor
    · rintro ⟨product, nonzero⟩
      have productNonzero : first * second ≠ 0 := by rwa [product]
      have firstNonzero := left_ne_zero_of_mul productNonzero
      have secondNonzero := right_ne_zero_of_mul productNonzero
      have firstDvd : first ∣ n := ⟨second, product.symm⟩
      have secondDvd : second ∣ n := ⟨first, by rw [mul_comm, product]⟩
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr firstNonzero,
          (Nat.le_of_dvd lower firstDvd).trans upper⟩,
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr secondNonzero,
          (Nat.le_of_dvd lower secondDvd).trans upper⟩⟩, product⟩
    · rintro ⟨_, product⟩
      exact ⟨product, Nat.one_le_iff_ne_zero.mp lower⟩
  have inner_domain {d : ℕ} (member : d ∈ indices) :
      indices.filter (fun n => d * n ∈ indices) = Icc 1 ⌊level / (d : ℝ)⌋₊ := by
    have dOne : 1 ≤ d := (mem_Icc.mp member).1
    have castOne : (1 : ℝ) ≤ d := by exact_mod_cast dOne
    have castPositive : (0 : ℝ) < d := zero_lt_one.trans_le castOne
    ext n
    constructor
    · intro inFilter
      obtain ⟨inOuter, product⟩ := mem_filter.mp inFilter
      have productBounds := mem_Icc.mp product
      have productReal : ((d * n : ℕ) : ℝ) ≤ level :=
        (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.mp productBounds.1)).mp productBounds.2
      push_cast at productReal
      exact mem_Icc.mpr ⟨(mem_Icc.mp inOuter).1, Nat.le_floor
        ((le_div_iff₀ castPositive).mpr (by rwa [mul_comm]))⟩
    · intro inInner
      obtain ⟨one, innerUpper⟩ := mem_Icc.mp inInner
      have innerReal : (n : ℝ) ≤ level / (d : ℝ) :=
        (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.mp one)).mp innerUpper
      have productReal : ((d * n : ℕ) : ℝ) ≤ level := by
        rw [Nat.cast_mul, mul_comm]
        exact (le_div_iff₀ castPositive).mp innerReal
      exact mem_filter.mpr
        ⟨mem_Icc.mpr ⟨one, Nat.le_floor (innerReal.trans (div_le_self levelNonnegative castOne))⟩,
          mem_Icc.mpr ⟨Nat.mul_pos dOne one, Nat.le_floor productReal⟩⟩
  change upperSwitchSelbergDenominator 1 level =
    ∑ d ∈ indices, upperSwitchSelbergG7Correction d * upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ))
  calc
    _ = ∑ n ∈ indices, ∑ pair ∈ pairs.filter (fun pair => pair.1 * pair.2 = n),
        upperSwitchSelbergG7Correction pair.1 * upperSwitchSelbergHarmonicCoefficient pair.2 := by
      rw [upperSwitchSelbergG7_eq_sum_coefficient, ← upperSwitchSelbergG7Correction_mul_harmonic]
      apply sum_congr rfl
      intro n member
      rw [ArithmeticFunction.mul_apply, divisors_eq member]
    _ = ∑ pair ∈ pairs, if pair.1 * pair.2 ∈ indices then
        upperSwitchSelbergG7Correction pair.1 * upperSwitchSelbergHarmonicCoefficient pair.2 else 0 := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro pair _
      by_cases member : pair.1 * pair.2 ∈ indices
      · rw [ite_eq_left member, sum_eq_single_of_mem (pair.1 * pair.2) member]
        · simp
        · intro index _ different
          simp [Ne.symm different]
      · rw [ite_eq_right member]
        apply sum_eq_zero
        intro index indexMember
        have different : pair.1 * pair.2 ≠ index := by
          intro equal
          exact member (equal.symm ▸ indexMember)
        exact ite_eq_right different
    _ = _ := by
      dsimp only [pairs]
      rw [sum_product]
      apply sum_congr rfl
      intro d member
      rw [← sum_filter, inner_domain member, upperSwitchSelbergCoprimeHarmonic, mul_sum]

#print axioms upperSwitchSelbergG7Correction_mul_harmonic
#print axioms upperSwitchSelbergG7_eq_sum_coefficient
#print axioms upperSwitchSelbergG7_eq_harmonicConvolution

end

end ChenSections.MiddleRevised
