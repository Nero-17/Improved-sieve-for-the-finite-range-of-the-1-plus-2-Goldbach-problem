import ChenSections.MiddleRevisedCentralFrequencyActualWeight
import ChenSections.MiddleRevisedCentralFrequencyDivisorMass
import ChenSections.MiddleRevisedCentralFrequencyLowTriples
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Finset Real ChenSections.SectionFour.Directed

noncomputable section

private theorem commonFrequency_coprimePrefix_dvd_reciprocal {level : ℝ} {d : ℕ} (dPos : 0 < d)
    (dCoprime : d.Coprime 210) :
    (∑ n ∈ (commonFrequencyCoprimePrefix level).filter (fun n => d ∣ n), 1 / (n : ℝ)) =
      upperSwitchSelbergCoprimeHarmonic (level / d) / (d : ℝ) := by
  have realPos : (0 : ℝ) < d := Nat.cast_pos.mpr dPos
  rw [← commonFrequency_coprimePrefix_sum_reciprocal, Finset.sum_div]
  symm
  apply Finset.sum_bij (fun q _ => d * q)
  · intro q member
    obtain ⟨qPos, below, coprime⟩ := mem_commonFrequencyCoprimePrefix.mp member
    refine mem_filter.mpr ⟨mem_commonFrequencyCoprimePrefix.mpr ⟨Nat.mul_pos dPos qPos, ?_,
      Nat.coprime_mul_iff_left.mpr ⟨dCoprime, coprime⟩⟩, dvd_mul_right d q⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ realPos).mp below
  · intro p _ q _ equal
    exact Nat.eq_of_mul_eq_mul_left dPos equal
  · intro n member
    obtain ⟨interval, q, rfl⟩ := mem_filter.mp member
    obtain ⟨prodPos, below, prodCoprime⟩ := mem_commonFrequencyCoprimePrefix.mp interval
    refine ⟨q, mem_commonFrequencyCoprimePrefix.mpr ⟨Nat.pos_of_ne_zero (fun zero => by simp [zero] at prodPos), ?_,
      (Nat.coprime_mul_iff_left.mp prodCoprime).2⟩, rfl⟩
    rw [le_div_iff₀ realPos, mul_comm, ← Nat.cast_mul]
    exact below
  · intro q _
    rw [div_div, Nat.cast_mul, mul_comm]

private theorem commonFrequency_harmonic_scaled_lower {level : ℝ} (positive : 0 < level)
    (logLower : 17.375 ≤ log level) :
    (3 / 4) * commonFrequencyHarmonicUpper level ≤ upperSwitchSelbergCoprimeHarmonic (level / 100) := by
  have log100 : log 100 ≤ (4.61 : ℝ) := by
    let enclosure := logRational (100 : ℚ)
    have valid : enclosure.valid = true := by decide +kernel
    have upper := (enclosure.sound valid).2.trans
      ((Rat.cast_le (K := ℝ)).mpr (show enclosure.hi ≤ (4.61 : ℚ) by decide +kernel))
    simpa using upper
  have logTenK : log 10000 ≤ (9.22 : ℝ) := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log100]
  have large : (10000 : ℝ) ≤ level := (Real.log_le_log_iff (by norm_num) positive).mp (logTenK.trans (by linarith))
  have scaledPositive : 0 < level / 100 := div_pos positive (by norm_num)
  have scaledError : (106 : ℝ) / (35 * (level / 100)) ≤ 0.031 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [large]
  have unscaledError : (106 : ℝ) / (35 * level) ≤ 0.00031 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [large]
  have error := (abs_le.mp (upperSwitchSelbergCoprimeHarmonic_error_sharp scaledPositive)).1
  rw [log_div positive.ne' (by norm_num)] at error
  unfold commonFrequencyHarmonicUpper
  linarith only [error, upperSwitchSelbergHarmonicOffset_bounds.1, scaledError, unscaledError, logLower, log100]

/-- Applying the pair sieve to the reciprocal weight leaves the frozen harmonic saving. -/
theorem commonFrequency_coprimeHarmonic_small_primes_le (N : ℕ) {level : ℝ} (positive : 0 < level)
    (logLower : 17.375 ≤ log level) :
    let sigma := ∑ p ∈ commonFrequencySmallExcludedPrimes N, 1 / (p : ℝ)
    commonFrequencyCoprimeHarmonic N level ≤ commonFrequencyHarmonicUpper level * (1 - 5 * sigma / 12) := by
  classical
  intro sigma
  let points := commonFrequencyCoprimePrefix level
  let primes := commonFrequencySmallExcludedPrimes N
  let harmonic := commonFrequencyHarmonicUpper level
  have selection (p : ℕ) (member : p ∈ primes) : p.Prime ∧ p ∣ N ∧ 7 < p ∧ p < 101 := by
    obtain ⟨factor, above, below⟩ := Finset.mem_filter.mp member
    exact ⟨Nat.prime_of_mem_primeFactors factor, Nat.dvd_of_mem_primeFactors factor, above, below⟩
  have coprime (p : ℕ) (member : p ∈ primes) : p.Coprime 210 :=
    (upperSwitchSelbergPrime_coprime210_iff (selection p member).1).mpr (selection p member).2.2.1
  have inclusion : points.filter (fun n => n.Coprime N) ⊆ points.filter (fun n => ∀ p ∈ primes, ¬ p ∣ n) := by
    intro n member
    obtain ⟨inPoints, tail⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inPoints, fun p included =>
      ( (selection p included).1.coprime_iff_not_dvd).mp (tail.of_dvd_right (selection p included).2.1).symm⟩
  have headBound : (∑ n ∈ points, 1 / (n : ℝ)) ≤ harmonic := by
    simpa only [points, harmonic, commonFrequency_coprimePrefix_sum_reciprocal] using commonFrequency_coprimeHarmonic_le positive
  have chord (p : ℕ) (member : p ∈ primes) :
      ((3 / 4 : ℝ) * harmonic) * (1 / (p : ℝ)) ≤ (∑ n ∈ points.filter (fun n => p ∣ n), 1 / (n : ℝ)) := by
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr (selection p member).1.pos
    have pLe : (p : ℝ) ≤ 100 := by exact_mod_cast (show p ≤ 100 by have := (selection p member).2.2.2; omega)
    rw [mul_one_div, commonFrequency_coprimePrefix_dvd_reciprocal (selection p member).1.pos (coprime p member)]
    exact div_le_div_of_nonneg_right ((commonFrequency_harmonic_scaled_lower positive logLower).trans
      (commonFrequency_coprimeHarmonic_mono (div_le_div_of_nonneg_left positive.le pPos pLe))) pPos.le
  have single := Finset.sum_le_sum chord
  rw [← Finset.mul_sum] at single
  change ((3 / 4 : ℝ) * harmonic) * sigma ≤ _ at single
  have pairPoint (pair : ℕ × ℕ) (member : pair ∈ primes.offDiag) :
      (∑ n ∈ points.filter (fun n => pair.1 * pair.2 ∣ n), 1 / (n : ℝ)) ≤
        harmonic * (1 / ((pair.1 * pair.2 : ℕ) : ℝ)) := by
    obtain ⟨first, second, _⟩ := mem_offDiag.mp member
    have productPos := Nat.mul_pos (selection pair.1 first).1.pos (selection pair.2 second).1.pos
    have realPos : (0 : ℝ) < ((pair.1 * pair.2 : ℕ) : ℝ) := Nat.cast_pos.mpr productPos
    have productOne : (1 : ℝ) ≤ ((pair.1 * pair.2 : ℕ) : ℝ) := by exact_mod_cast productPos
    have productCoprime : (pair.1 * pair.2).Coprime 210 :=
      Nat.coprime_mul_iff_left.mpr ⟨coprime pair.1 first, coprime pair.2 second⟩
    rw [commonFrequency_coprimePrefix_dvd_reciprocal productPos productCoprime, mul_one_div]
    exact div_le_div_of_nonneg_right ((commonFrequency_coprimeHarmonic_mono (div_le_self positive.le productOne)).trans
      (commonFrequency_coprimeHarmonic_le positive)) realPos.le
  have pairs := Finset.sum_le_sum pairPoint
  rw [← Finset.mul_sum] at pairs
  have harmonicNonneg : 0 ≤ harmonic := (commonFrequency_coprimeHarmonic_nonneg N level).trans
    ((commonFrequency_coprimeHarmonic_le_unrestricted N level).trans (commonFrequency_coprimeHarmonic_le positive))
  have pairTotal := pairs.trans (mul_le_mul_of_nonneg_left (commonFrequency_pair_reciprocal_le primes) harmonicNonneg)
  change _ ≤ harmonic * sigma ^ 2 at pairTotal
  have avoided := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ)) inclusion
    (fun _ _ _ => by positivity)
  have sieve := commonFrequency_pair_sieve points primes (fun n => 1 / (n : ℝ)) (fun _ _ => by positivity)
    (fun p member => (selection p member).1)
  have first : commonFrequencyCoprimeHarmonic N level ≤ harmonic * (1 - (3 / 4) * sigma + sigma ^ 2 / 2) := by
    change commonFrequencyCoprimeHarmonic N level ≤ _ at avoided
    linarith only [avoided, sieve, headBound, single, pairTotal]
  have sigmaNonneg : 0 ≤ sigma := Finset.sum_nonneg (fun _ _ => by positivity)
  have sigmaUpper : sigma ≤ 2 / 3 := (commonFrequency_smallExcludedPrimes_bounds N).2
  have squared := mul_le_mul_of_nonneg_left sigmaUpper sigmaNonneg
  exact first.trans (mul_le_mul_of_nonneg_left (by nlinarith only [squared]) harmonicNonneg)

/-- The actual high-conductor short length term absorbs one tilt into its three harmonic factors. -/
theorem commonFrequency_actual_weighted_harmonic_cube {N : ℕ} (NPos : 0 < N) {level : ℝ} (positive : 0 < level)
    (logLower : 17.375 ≤ log level) :
    commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) (log (N : ℝ)) *
      commonFrequencyCoprimeHarmonic N level ^ 3 ≤ commonFrequencyHarmonicUpper level ^ 3 := by
  have harmonicNonneg : 0 ≤ commonFrequencyHarmonicUpper level :=
    (commonFrequency_coprimeHarmonic_nonneg N level).trans
      ((commonFrequency_coprimeHarmonic_le_unrestricted N level).trans (commonFrequency_coprimeHarmonic_le positive))
  exact commonFrequency_weighted_harmonic_cube (Finset.sum_nonneg (fun _ _ => by positivity))
    (commonFrequency_coprimeHarmonic_nonneg N level) harmonicNonneg
    (commonFrequency_actual_tail_weight_bounds NPos).1
    (commonFrequency_coprimeHarmonic_small_primes_le N positive logLower)

#print axioms commonFrequency_coprimeHarmonic_small_primes_le
#print axioms commonFrequency_actual_weighted_harmonic_cube

end

end ChenSections.MiddleRevised
