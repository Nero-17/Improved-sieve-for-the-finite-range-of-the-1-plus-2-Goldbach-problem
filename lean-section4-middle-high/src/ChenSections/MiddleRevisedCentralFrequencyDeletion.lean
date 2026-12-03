import ChenSections.MiddleRevisedCentralFrequencyColumns
import ChenSections.Section4SpectralPrime

namespace ChenSections.MiddleRevised

open Finset Real Section4Spectrum LowerSwitchedProofMellin

noncomputable section

/-- A physical prime column with the common principal primes excluded. -/
def commonFrequencyPrunedPrimeColumn (window : Window) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N excluded : ℕ) (height : ℝ) : ℂ :=
  column (((range N).filter Nat.Prime).filter (fun p => p.Coprime excluded))
    (fun p => ((window.ramp (log (p : ℝ)) : ℝ) : ℂ) * χ (p : ZMod q)) (critical height)

private theorem commonFrequency_log_primeFactors_le {n : ℕ} (positive : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p : ℝ)) ≤ log (n : ℝ) := by
  have productPositive : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos fun p member => (Nat.prime_of_mem_primeFactors member).pos
  have logProduct : (∑ p ∈ n.primeFactors, log (p : ℝ)) = log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
    push_cast
    exact (log_prod (fun _ member => by exact_mod_cast (Nat.prime_of_mem_primeFactors member).ne_zero)).symm
  rw [logProduct]
  exact log_le_log (by exact_mod_cast productPositive)
    (by exact_mod_cast Nat.le_of_dvd positive (Nat.prod_primeFactors_dvd n))

/-- Passing to the inducing primitive character costs the sum of the prime
divisors removed by the original modulus and the principal factors. -/
theorem commonFrequency_prunedPrimeColumn_primitive_le (window : Window) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) {excluded : ℕ} (excludedPositive : 0 < excluded)
    {left : ℝ} (leftPositive : 0 < left) (leftOrdered : left ≤ window.left) (height : ℝ) :
    ‖commonFrequencyPrunedPrimeColumn window χ N excluded height -
        window.primeColumn χ.primitiveCharacter N height‖ ≤
      (exp (-left / 2) / left) * log ((q * excluded : ℕ) : ℝ) := by
  let primes := (range N).filter Nat.Prime
  let term (p : ℕ) : ℂ := (((window.ramp (log (p : ℝ)) : ℝ) : ℂ) * χ (p : ZMod q)) *
    (p : ℂ) ^ (-(critical height))
  let primitiveTerm (p : ℕ) : ℂ := (((window.ramp (log (p : ℝ)) : ℝ) : ℂ) *
      χ.primitiveCharacter (p : ZMod χ.conductor)) * (p : ℂ) ^ (-(critical height))
  have productPositive : 0 < q * excluded := Nat.mul_pos (NeZero.pos q) excludedPositive
  have chargeNonnegative : 0 ≤ exp (-left / 2) / left := div_nonneg (exp_pos _).le leftPositive.le
  have localBound (p : ℕ) (member : p ∈ primes) :
      ‖(if p.Coprime excluded then term p else 0) - primitiveTerm p‖ ≤
        if p ∣ q * excluded then (exp (-left / 2) / left) * log (p : ℝ) else 0 := by
    have prime := (mem_filter.mp member).2
    by_cases divides : p ∣ q * excluded
    · have activeZero : (if p.Coprime excluded then term p else 0) = 0 := by
        by_cases coprime : p.Coprime excluded
        · have noCoprime : ¬p.Coprime q := fun leftCoprime =>
            (prime.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mpr ⟨leftCoprime, coprime⟩)) divides
          have valueZero : χ (p : ZMod q) = 0 := by
            simpa only [Int.cast_natCast] using (χ.apply_eq_zero_iff (p : ℤ)).mpr
              (fun co => noCoprime (Nat.isCoprime_iff_coprime.mp co))
          rw [ite_eq_left coprime]
          simp [term, valueZero]
        · exact ite_eq_right coprime
      rw [ite_eq_left divides, activeZero, zero_sub, norm_neg]
      by_cases before : log (p : ℝ) ≤ window.left
      · have logNonnegative : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast prime.one_le)
        simpa only [primitiveTerm, window.left_zero before, Complex.ofReal_zero, zero_mul, norm_zero] using
          mul_nonneg chargeNonnegative logNonnegative
      have pPositive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
      have windowLower : left ≤ log (p : ℝ) := leftOrdered.trans (lt_of_not_ge before).le
      have rampNonnegative : 0 ≤ window.ramp (log (p : ℝ)) := le_max_left _ _
      have rampUpper : window.ramp (log (p : ℝ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have powerNorm : ‖(p : ℂ) ^ (-(critical height))‖ = exp (-log (p : ℝ) / 2) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos pPositive, Complex.neg_re,
          critical_re, Real.rpow_def_of_pos pPositive]
        congr 1
        ring
      simp only [primitiveTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg rampNonnegative, powerNorm]
      calc
        _ ≤ exp (-log (p : ℝ) / 2) :=
          mul_le_of_le_one_left (exp_pos _).le
            ((mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _) rampNonnegative).trans
              (by simpa only [mul_one] using rampUpper))
        _ ≤ exp (-left / 2) := exp_le_exp.mpr (by linarith only [windowLower])
        _ ≤ exp (-left / 2) * (log (p : ℝ) / left) :=
          le_mul_of_one_le_right (exp_pos _).le ((one_le_div leftPositive).mpr windowLower)
        _ = _ := by ring
    · have coprime := Nat.coprime_mul_iff_right.mp (prime.coprime_iff_not_dvd.mpr divides)
      have valueEqual : χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod q) := by
        simpa only [Int.cast_natCast] using
          χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr coprime.1)
      rw [ite_eq_left coprime.2, ite_eq_right divides]
      simp [term, primitiveTerm, valueEqual]
  have subset : primes.filter (fun p => p ∣ q * excluded) ⊆ (q * excluded).primeFactors := by
    intro p member
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp member).1).2,
      (mem_filter.mp member).2, productPositive.ne'⟩
  change ‖(∑ p ∈ primes.filter (fun p => p.Coprime excluded), term p) - ∑ p ∈ primes, primitiveTerm p‖ ≤ _
  rw [sum_filter, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primes, ‖(if p.Coprime excluded then term p else 0) - primitiveTerm p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ primes, if p ∣ q * excluded then (exp (-left / 2) / left) * log (p : ℝ) else 0 :=
      sum_le_sum localBound
    _ = ∑ p ∈ primes.filter (fun p => p ∣ q * excluded), (exp (-left / 2) / left) * log (p : ℝ) :=
      (sum_filter (s := primes) (fun p => p ∣ q * excluded) (fun p => (exp (-left / 2) / left) * log (p : ℝ))).symm
    _ ≤ ∑ p ∈ (q * excluded).primeFactors, (exp (-left / 2) / left) * log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg subset fun p member _ => mul_nonneg chargeNonnegative
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors member).one_le))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (commonFrequency_log_primeFactors_le productPositive) chargeNonnegative

#print axioms commonFrequency_prunedPrimeColumn_primitive_le

end

end ChenSections.MiddleRevised
