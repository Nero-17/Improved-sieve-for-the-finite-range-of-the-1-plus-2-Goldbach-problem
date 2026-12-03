import ChenSections.MiddleRevisedCentralFrequencyDeletion
import ChenSections.MiddleRevisedCentralFrequencyLowMellin

namespace ChenSections.MiddleRevised

open Finset Real MeasureTheory Section4Spectrum LowerSwitchedProofMellin
open ChenSections.SectionFour.QuadraticMellin ChenMiddle.Conversion

noncomputable section

/-- The low conductor uses the complete smooth short and long prime hats. -/
def commonFrequencyLowPrimeValue {N q : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (excluded : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  let primes := (range N).filter Nat.Prime
  let short (p : ℕ) : ℂ := ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  let long (p : ℕ) : ℂ := ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  (1 / 4 : ℂ) * ∑ p ∈ primes.filter (fun p => p.Coprime excluded), ∑ r ∈ primes, ∑ s ∈ primes,
    short p * long r * long s * (quadraticProfile (log (N : ℝ)) 4 ((p : ℝ) * r * s / (N : ℝ)) : ℂ)

theorem commonFrequency_prunedPrimeColumn_continuous (window : Window) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N excluded : ℕ) : Continuous (commonFrequencyPrunedPrimeColumn window χ N excluded) := by
  unfold commonFrequencyPrunedPrimeColumn
  exact continuous_column_on_line _ _ fun p membership => (mem_filter.mp (mem_filter.mp membership).1).2.pos

theorem commonFrequency_low_prime_mellin {N q : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (excluded : ℕ) (χ : DirichletCharacter ℂ q) :
    commonFrequencyLowPrimeValue lengthLower excluded χ =
      (1 / 4 : ℂ) * ((1 / (2 * π) : ℝ) • ∫ height : ℝ,
        SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical height) *
          ((N : ℂ) ^ critical height *
            commonFrequencyPrunedPrimeColumn (commonFrequencyShortWindow lengthLower) χ N excluded height *
            commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow lengthLower) χ N 1 height *
            commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow lengthLower) χ N 1 height)) := by
  let primes := (range N).filter Nat.Prime
  let short (p : ℕ) : ℂ := ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  let long (p : ℕ) : ℂ := ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  have primePositive (p : ℕ) (member : p ∈ primes) : 0 < p := (mem_filter.mp member).2.pos
  have integral := triple_columns (primes.filter (fun p => p.Coprime excluded)) primes primes short long long
    ((by norm_num : (43 : ℝ) ≤ 90).trans lengthLower) (Nat.cast_pos.mpr NPositive)
    (fun p member => primePositive p (mem_filter.mp member).1) primePositive primePositive
  unfold commonFrequencyLowPrimeValue commonFrequencyPrunedPrimeColumn
  simp only [filter_true_of_mem (fun p _ => Nat.coprime_one_right p)]
  simpa only [primes, short, long, Complex.ofReal_natCast] using
    congrArg (fun value : ℂ => (1 / 4 : ℂ) * value) integral

/-- Take norms in the actual low prime sum, retaining the critical-line
factor `√N` and the original ordered coefficient. -/
theorem commonFrequency_low_prime_norm_le_integral {N q : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (NPositive : 0 < N) (excluded : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖commonFrequencyLowPrimeValue lengthLower excluded χ‖ ≤ sqrt (N : ℝ) *
      (∫ y : ℝ, (1 / 4) *
        (‖SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical y)‖ / (2 * π)) *
        ‖commonFrequencyPrunedPrimeColumn (commonFrequencyShortWindow lengthLower) χ N excluded y‖ *
        ‖commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow lengthLower) χ N 1 y‖ ^ 2) := by
  let transform (y : ℝ) := SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical y)
  let short := commonFrequencyPrunedPrimeColumn (commonFrequencyShortWindow lengthLower) χ N excluded
  let long := commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow lengthLower) χ N 1
  let value (y : ℝ) := transform y * ((N : ℂ) ^ critical y * short y * long y * long y)
  have NReal : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have weightNonnegative : 0 ≤ 1 / (2 * π) := by positivity
  have pointwise (y : ℝ) : ‖value y‖ = sqrt (N : ℝ) * (‖transform y‖ * ‖short y‖ * ‖long y‖ ^ 2) := by
    unfold value
    simp only [norm_mul]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos NReal, critical_re, sqrt_eq_rpow]
    ring
  rw [commonFrequency_low_prime_mellin lengthLower NPositive]
  change ‖(1 / 4 : ℂ) * ((1 / (2 * π) : ℝ) • ∫ y : ℝ, value y)‖ ≤
    sqrt (N : ℝ) * ∫ y : ℝ, (1 / 4) * (‖transform y‖ / (2 * π)) * ‖short y‖ * ‖long y‖ ^ 2
  rw [norm_mul, norm_smul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
    Real.norm_eq_abs, abs_of_nonneg weightNonnegative]
  calc
    _ ≤ (1 / 4) * ((1 / (2 * π)) * ∫ y : ℝ, ‖value y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm value) weightNonnegative)
        (by norm_num)
    _ = _ := by
      simp_rw [pointwise, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by ring

#print axioms commonFrequency_low_prime_mellin
#print axioms commonFrequency_low_prime_norm_le_integral

end

end ChenSections.MiddleRevised
