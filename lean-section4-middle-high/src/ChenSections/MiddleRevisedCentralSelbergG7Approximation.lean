import ChenSections.MiddleRevisedCentralSelbergG7Moments
import ChenSections.MiddleRevisedCentralSelbergNormalizer

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- Harmonic approximation passes through the exact finite convolution.
Its linear logarithmic term cancels at every prime of the Euler support. -/
theorem upperSwitchSelbergG7_harmonicApproximation {level offset : ℝ} (levelPositive : 0 < level)
    (harmonicApprox : ∀ x : ℝ, 0 < x →
      |upperSwitchSelbergCoprimeHarmonic x - (8 / 35) * (log x + offset)| ≤
        0.8 * x ^ (-(2 / 5) : ℝ)) :
    |upperSwitchSelbergDenominator 1 level -
        (8 / 35) * (log level + offset) *
          (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors, upperSwitchSelbergG7Correction d)| ≤
      0.8 * level ^ (-(2 / 5) : ℝ) *
        (∏ p ∈ upperSwitchSelbergG7PrimeSupport level,
          (1 + (1 / ((p : ℝ) * ((p : ℝ) - 2))) *
            (2 * (p : ℝ) ^ (2 / 5 : ℝ) + (p : ℝ) ^ (4 / 5 : ℝ)))) := by
  let divisors := (upperSwitchSelbergG7SupportModulus level).divisors
  have divisorPositive (d : ℕ) (member : d ∈ divisors) : (0 : ℝ) < d := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors member)
      (upperSwitchSelbergG7SupportModulus_pos level)
  have main :
      (∑ d ∈ divisors, upperSwitchSelbergG7Correction d * ((8 / 35) * (log (level / (d : ℝ)) + offset))) =
        (8 / 35) * (log level + offset) * (∑ d ∈ divisors, upperSwitchSelbergG7Correction d) := by
    calc
      _ = ∑ d ∈ divisors, ((8 / 35) * (log level + offset) * upperSwitchSelbergG7Correction d -
          (8 / 35) * (upperSwitchSelbergG7Correction d * log (d : ℝ))) := by
        apply sum_congr rfl
        intro d member
        rw [log_div levelPositive.ne' (divisorPositive d member).ne']
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        change _ - (8 / 35) * (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors,
          upperSwitchSelbergG7Correction d * log (d : ℝ)) = _
        rw [upperSwitchSelbergG7_correctionLogMoment, mul_zero, sub_zero]
  have difference :
      upperSwitchSelbergDenominator 1 level -
        (8 / 35) * (log level + offset) * (∑ d ∈ divisors, upperSwitchSelbergG7Correction d) =
          ∑ d ∈ divisors, upperSwitchSelbergG7Correction d *
            (upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ)) -
              (8 / 35) * (log (level / (d : ℝ)) + offset)) := by
    rw [upperSwitchSelbergG7_eq_finiteEulerConvolution levelPositive.le, ← main]
    symm
    simp only [mul_sub, sum_sub_distrib]
    rfl
  rw [difference, ← upperSwitchSelbergG7_correctionErrorMass]
  calc
    _ ≤ ∑ d ∈ divisors, |upperSwitchSelbergG7Correction d *
        (upperSwitchSelbergCoprimeHarmonic (level / (d : ℝ)) -
          (8 / 35) * (log (level / (d : ℝ)) + offset))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divisors, (0.8 * level ^ (-(2 / 5) : ℝ)) *
        (|upperSwitchSelbergG7Correction d| * (d : ℝ) ^ (2 / 5 : ℝ)) := by
      apply sum_le_sum
      intro d member
      have dPositive := divisorPositive d member
      have scale :
          (level / (d : ℝ)) ^ (-(2 / 5) : ℝ) = level ^ (-(2 / 5) : ℝ) * (d : ℝ) ^ (2 / 5 : ℝ) := by
        rw [div_rpow levelPositive.le dPositive.le, rpow_neg dPositive.le, div_inv_eq_mul]
      have localBound := harmonicApprox (level / (d : ℝ)) (div_pos levelPositive dPositive)
      rw [abs_mul]
      rw [scale] at localBound
      exact (mul_le_mul_of_nonneg_left localBound (abs_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [mul_sum]

/-- The finite signed mass uses precisely the twin-prime factors through R. -/
theorem upperSwitchSelbergG7_correctionMass_twin {level : ℝ} (headBelow : 7 ≤ level) :
    (8 / 35) * (∑ d ∈ (upperSwitchSelbergG7SupportModulus level).divisors,
      upperSwitchSelbergG7Correction d) =
        5 / (32 * UpperProduct.finiteTwinProduct ((⌊level⌋₊ : ℝ) + 1)) := by
  classical
  let cutoff := (⌊level⌋₊ : ℝ) + 1
  have endpoint {p : ℕ} (positive : p ≠ 0) : (p : ℝ) < cutoff ↔ (p : ℝ) ≤ level := by
    rw [show cutoff = ((⌊level⌋₊ + 1 : ℕ) : ℝ) by simp [cutoff], Nat.cast_lt,
      Nat.lt_succ_iff, Nat.le_floor_iff' positive]
  have headEnum : ∀ p ∈ Icc 3 7, p.Prime → p ∈ upperSwitchSelbergHeadPrimes := by decide
  have split : UpperProduct.oddPrimesBelow cutoff =
      upperSwitchSelbergHeadPrimes ∪ upperSwitchSelbergG7PrimeSupport level := by
    ext p
    simp only [UpperProduct.oddPrimesBelow, mem_filter, UpperProduct.mem_primesBelow, mem_union,
      mem_upperSwitchSelbergG7PrimeSupport]
    constructor
    · rintro ⟨⟨prime, below⟩, lower⟩
      by_cases head : p ≤ 7
      · exact Or.inl (headEnum p (mem_Icc.mpr ⟨lower, head⟩) prime)
      · exact Or.inr ⟨prime, lt_of_not_ge head, (endpoint prime.ne_zero).mp below⟩
    · rintro (head | ⟨prime, lower, below⟩)
      · obtain ⟨prime, lower, headBound⟩ := upperSwitchSelbergHeadPrimes_facts head
        have upper : (p : ℝ) ≤ 7 := by exact_mod_cast headBound
        exact ⟨⟨prime, (endpoint prime.ne_zero).mpr (upper.trans headBelow)⟩, lower⟩
      · exact ⟨⟨prime, (endpoint prime.ne_zero).mpr below⟩, (by decide : 2 < 7).trans lower⟩
  have disjoint : Disjoint upperSwitchSelbergHeadPrimes (upperSwitchSelbergG7PrimeSupport level) :=
    disjoint_left.mpr fun _ head tail => (not_le_of_gt (mem_upperSwitchSelbergG7PrimeSupport.mp tail).2.1)
      (upperSwitchSelbergHeadPrimes_facts head).2.2
  have headProduct :
      (∏ p ∈ upperSwitchSelbergHeadPrimes, UpperProduct.twinFactor p) = (175 / 256 : ℝ) := by
    rw [upperSwitchSelbergHeadPrimes, prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
      prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)), prod_singleton]
    norm_num [UpperProduct.twinFactor]
  have twinProduct :
      UpperProduct.finiteTwinProduct cutoff =
        (175 / 256) * (∏ p ∈ upperSwitchSelbergG7PrimeSupport level, UpperProduct.twinFactor p) := by
    rw [UpperProduct.finiteTwinProduct, split, prod_union disjoint, headProduct]
  have tailCancellation :
      (∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) *
        (∏ p ∈ upperSwitchSelbergG7PrimeSupport level, UpperProduct.twinFactor p) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p member
    have lower : (7 : ℝ) < p := by
      exact_mod_cast (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1
    have nonzero : (p : ℝ) ≠ 0 := by linarith
    have oneNonzero : (p : ℝ) - 1 ≠ 0 := by linarith
    have twoNonzero : (p : ℝ) - 2 ≠ 0 := by linarith
    unfold UpperProduct.twinFactor
    field_simp [nonzero, oneNonzero, twoNonzero]
    ring
  have cutoffLower : 2 < cutoff := by
    have floorSeven : 7 ≤ ⌊level⌋₊ := Nat.le_floor (by simpa using headBelow)
    have floorSevenCast : (7 : ℝ) ≤ (⌊level⌋₊ : ℝ) := by exact_mod_cast floorSeven
    dsimp only [cutoff]
    linarith
  have twinPositive : 0 < UpperProduct.infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have finitePositive : 0 < UpperProduct.finiteTwinProduct cutoff :=
    twinPositive.trans_le ((one_le_div twinPositive).mp (UpperProduct.twinProduct_ratio cutoff cutoffLower).1)
  change (8 / 35) * _ = 5 / (32 * UpperProduct.finiteTwinProduct cutoff)
  apply (eq_div_iff (mul_pos (by norm_num) finitePositive).ne').mpr
  rw [upperSwitchSelbergG7_correctionMass, twinProduct]
  calc
    _ = (5 : ℝ) * ((∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) *
        (∏ p ∈ upperSwitchSelbergG7PrimeSupport level, UpperProduct.twinFactor p)) := by ring
    _ = _ := by rw [tailCancellation]; norm_num

#print axioms upperSwitchSelbergG7_harmonicApproximation
#print axioms upperSwitchSelbergG7_correctionMass_twin

end

end ChenSections.MiddleRevised
