import SprintCentralAbelMertensNumber
import SprintCentralAbelMertens
import SprintCentralAbelDensityBudget
import SprintTailDistributionCoordinates
import OrdinaryPrefix

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.LowerRowProof ChenSections.MiddleRevised

private theorem tailReciprocal_anchor_defect :
    (0.13 : ℝ) * (105 / 4) * exp (-(105 / 4) / 2) ≤ 0.00001 := by
  set enclosure := ChenSections.SectionFour.Directed.expRational (-(105 / 4 : ℚ) / 2)
  have valid : enclosure.valid = true := by decide +kernel
  have checked : enclosure.hi ≤ 0.000002 := by decide +kernel
  have price := (enclosure.sound valid).2.trans (Rat.cast_le.mpr checked)
  norm_num [enclosure] at price
  nlinarith only [price]

/-- Above the tail anchor, the true right-cutoff harmonic prefix is bounded
by the common logarithm and a directed Meissel–Mertens upper constant. -/
theorem tail_distribution_harmonic_prefix [GeneralizedRiemannHypothesis] {length : ℝ}
    (tail : 280 ≤ length) :
    centralHarmonicPrefix (exp ((3 / 32) * length)) ≤ log ((3 / 32) * length) + 0.261522 := by
  have logLarge : (105 / 4 : ℝ) ≤ (3 / 32) * length := by linarith only [tail]
  have expLarge : (10 : ℝ)^9 ≤ exp ((3 / 32) * length) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    have logTen : log (10 : ℝ) ≤ 5 / 2 := by
      have series := sum_le_exp_of_nonneg (x := (5 / 2 : ℝ)) (by norm_num) 5
      norm_num [sum_range_succ, Nat.factorial] at series
      exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)).mpr (by linarith only [series])
    linarith only [logLarge, logTen]
  have raw := (abs_le.mp (centralHarmonicPrefix_abs_defect_exp expLarge
    (by linarith only [logLarge]))).2
  have decay := mul_le_mul_of_nonneg_left (centralAbel_density_antitone
    (by norm_num : (2 : ℝ) ≤ 105 / 4) logLarge) (by norm_num : (0 : ℝ) ≤ 0.13)
  have price : 0.13 * ((3 / 32) * length) * exp (-((3 / 32) * length) / 2) ≤ 0.00001 := by
    calc
      _ = 0.13 * (((3 / 32) * length) * exp (-((3 / 32) * length) / 2)) := by ring
      _ ≤ 0.13 * ((105 / 4 : ℝ) * exp (-(105 / 4) / 2)) := decay
      _ = 0.13 * (105 / 4 : ℝ) * exp (-(105 / 4) / 2) := by ring
      _ ≤ _ := tailReciprocal_anchor_defect
  linarith only [raw, price, centralMertensConstant_le]

private theorem tailReciprocalPrefix_real (r : ℕ) :
    centralHarmonicPrefix (r : ℝ) = (tailLastPrimeReciprocalPrefix r : ℝ) := by
  unfold centralHarmonicPrefix tailLastPrimeReciprocalPrefix
  simp only [Nat.floor_natCast, Rat.cast_sum]
  have support : Icc 0 r = range (r + 1) := by
    ext p
    simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
    omega
  rw [support, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases primality : p.Prime <;> simp [primality]

/-- Actual harmonic predecessor mass for a terminal prime. -/
theorem tail_actual_predecessor_harmonic [GeneralizedRiemannHypothesis] {length : ℝ} {r : ℕ}
    (tail : 280 ≤ length) (last : 11 ≤ r)
    (physical : (r : ℝ) ≤ exp ((3 / 32) * length)) :
    (∑ p ∈ (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => r < p),
        1 / (p : ℝ)) ≤ log ((3 / 32) * length) + 0.261522 - (tailLastPrimeReciprocalPrefix r : ℝ) := by
  have expansion := centralHarmonicPrefix_add_mass physical
  have identity : reciprocalPrimeMass (r : ℝ) (exp ((3 / 32) * length)) =
      ∑ p ∈ (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => r < p), 1 / (p : ℝ) := by
    unfold reciprocalPrimeMass ordinaryPrimePrefix
    simp only [Nat.floor_natCast]
    congr 1
    ext p
    simp only [mem_filter, mem_Ioc, mem_range]
    constructor
    · rintro ⟨⟨greater, before⟩, prime⟩
      exact ⟨⟨by omega, by omega, prime⟩, greater⟩
    · rintro ⟨⟨before, aboveHead, prime⟩, greater⟩
      exact ⟨⟨greater, by omega⟩, prime⟩
  rw [identity, tailReciprocalPrefix_real] at expansion
  linarith only [expansion, tail_distribution_harmonic_prefix tail]

#print axioms tail_actual_predecessor_harmonic

end UnifiedSievePilot
