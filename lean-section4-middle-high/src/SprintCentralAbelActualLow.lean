import SprintCentralAbelPrimeMeasure
import SprintCentralAbelReciprocal

namespace UnifiedSievePilot

open ChenSections.MiddleRevised MeasureTheory Real Set
open scoped Classical

noncomputable section

private theorem centralReciprocalLogRatio {length start : ℝ} (lengthPositive : 0 < length)
    (startPositive : 0 < start) :
    log (log (exp ((21 / 80) * length))) - log (log (exp (start * length))) =
      log (21 / 80) - log start := by
  rw [log_exp, log_exp, log_mul (by norm_num : (21 / 80 : ℝ) ≠ 0) lengthPositive.ne',
    log_mul startPositive.ne' lengthPositive.ne']
  ring

private theorem centralMarkedWeight_nonneg {prime : ℕ} (naturalPrime : prime.Prime) :
    0 ≤ (1 : ℝ) / (2 * ((prime : ℝ) - 1)) := by
  have twoLe : (2 : ℝ) ≤ prime := by exact_mod_cast naturalPrime.two_le
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (by linarith only [twoLe]))

private theorem centralPrimeMeasure_open_le {N : ℕ} {start : ℝ}
    (lengthPositive : 0 < log (N : ℝ)) :
    (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
      centralOpenReciprocalMass (exp (start * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))) := by
  rw [centralMarkedPrimeMeasure_real, centralOpenReciprocalMass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro prime member
    simp only [Finset.mem_filter] at member
    obtain ⟨physical, coordinate⟩ := member
    have naturalPrime := (pilotPrunedLowMark_support physical).1
    have primePositive : (0 : ℝ) < prime := by exact_mod_cast naturalPrime.pos
    change start < log (prime : ℝ) / log (N : ℝ) ∧
      log (prime : ℝ) / log (N : ℝ) ≤ 21 / 80 at coordinate
    have low := (lt_log_iff_exp_lt primePositive).1 ((lt_div_iff₀ lengthPositive).1 coordinate.1)
    have high := (log_le_iff_le_exp primePositive).1 ((div_le_iff₀ lengthPositive).1 coordinate.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (exp_pos _).le).2 low, (Nat.le_floor_iff (exp_pos _).le).2 high⟩,
      naturalPrime⟩
  · intro prime member _
    exact centralMarkedWeight_nonneg (Finset.mem_filter.mp member).2

private theorem centralPrimeMeasure_closed_le {N : ℕ} {start : ℝ}
    (lengthPositive : 0 < log (N : ℝ)) :
    (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
      centralClosedReciprocalMass (exp (start * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))) := by
  rw [centralMarkedPrimeMeasure_real, centralClosedReciprocalMass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro prime member
    simp only [Finset.mem_filter] at member
    obtain ⟨physical, coordinate⟩ := member
    have naturalPrime := (pilotPrunedLowMark_support physical).1
    have primePositive : (0 : ℝ) < prime := by exact_mod_cast naturalPrime.pos
    change start ≤ log (prime : ℝ) / log (N : ℝ) ∧
      log (prime : ℝ) / log (N : ℝ) ≤ 21 / 80 at coordinate
    have low := (le_log_iff_exp_le primePositive).1 ((le_div_iff₀ lengthPositive).1 coordinate.1)
    have high := (log_le_iff_le_exp primePositive).1 ((div_le_iff₀ lengthPositive).1 coordinate.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr low, (Nat.le_floor_iff (exp_pos _).le).2 high⟩, naturalPrime⟩
  · intro prime member _
    exact centralMarkedWeight_nonneg (Finset.mem_filter.mp member).2

/-- Translate reciprocal suffix inequalities in prime coordinates to the
physical low-mark measures in logarithmic coordinates. -/
private theorem centralMarkedPrimeMeasure_suffixes_of_raw {N : ℕ} {fee : ℝ}
    (lengthPositive : 0 < log (N : ℝ))
    (openBound : ∀ start ∈ Icc (exp ((3 / 32) * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))),
      centralOpenReciprocalMass start (exp ((21 / 80) * log (N : ℝ))) ≤
        (log (log (exp ((21 / 80) * log (N : ℝ)))) - log (log start)) / 2 + fee)
    (closedBound : ∀ start ∈ Ioc (exp ((3 / 32) * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))),
      centralClosedReciprocalMass start (exp ((21 / 80) * log (N : ℝ))) ≤
        (log (log (exp ((21 / 80) * log (N : ℝ)))) - log (log start)) / 2 + fee) :
    (∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + fee) ∧
    (∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + fee) := by
  constructor
  · intro start bounds
    have startPositive := (by norm_num : (0 : ℝ) < 3 / 32).trans_le bounds.1
    have leftOrder := exp_le_exp.mpr (mul_le_mul_of_nonneg_right bounds.1 lengthPositive.le)
    have rightOrder := exp_le_exp.mpr (mul_le_mul_of_nonneg_right bounds.2 lengthPositive.le)
    have mass := (centralPrimeMeasure_open_le (start := start) lengthPositive).trans
      (openBound _ ⟨leftOrder, rightOrder⟩)
    rw [centralReciprocalLogRatio lengthPositive startPositive] at mass
    rwa [centralMarkedContinuousMeasure_real_Ioc startPositive bounds.2]
  · intro start bounds
    have startPositive := (by norm_num : (0 : ℝ) < 3 / 32).trans bounds.1
    have leftOrder := exp_lt_exp.mpr (mul_lt_mul_of_pos_right bounds.1 lengthPositive)
    have rightOrder := exp_le_exp.mpr (mul_le_mul_of_nonneg_right bounds.2 lengthPositive.le)
    have mass := (centralPrimeMeasure_closed_le (start := start) lengthPositive).trans
      (closedBound _ ⟨leftOrder, rightOrder⟩)
    rw [centralReciprocalLogRatio lengthPositive startPositive] at mass
    rwa [centralMarkedContinuousMeasure_real_Icc startPositive bounds.2]

/-- A uniform signed harmonic-prime discrepancy gives the actual low marked
prime measure bounds used by Abel transport. The left-closed suffixes have
the same error, without a separate atom surcharge. -/
theorem centralMarkedPrimeMeasure_suffixes_of_harmonic {N : ℕ} {harmonicFee : ℝ}
    (lengthPositive : 0 < log (N : ℝ))
    (harmonic : ∀ start ∈ Icc (exp ((3 / 32) * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))),
      reciprocalPrimeMass start (exp ((21 / 80) * log (N : ℝ))) ≤
        log (log (exp ((21 / 80) * log (N : ℝ)))) - log (log start) + harmonicFee) :
    (∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) +
          (harmonicFee + 1 / (exp ((3 / 32) * log (N : ℝ)) - 1)) / 2) ∧
    (∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) +
          (harmonicFee + 1 / (exp ((3 / 32) * log (N : ℝ)) - 1)) / 2) := by
  have cutoffLarge : 1 < exp ((3 / 32) * log (N : ℝ)) := one_lt_exp_iff.mpr (by positivity)
  exact centralMarkedPrimeMeasure_suffixes_of_raw lengthPositive
    (fun start member => centralOpenReciprocalMass_le cutoffLarge member.1 member.2 (harmonic start member))
    (fun _ member => centralClosedReciprocalMass_le cutoffLarge member.1 member.2 harmonic)

/-- The actual low-mark suffix bounds with the reduced odd-prime correction. -/
theorem centralMarkedPrimeMeasure_suffixes_of_harmonic_twoThirds {N : ℕ} {harmonicFee : ℝ}
    (lengthPositive : 0 < log (N : ℝ)) (cutoffLarge : 2 ≤ exp ((3 / 32) * log (N : ℝ)))
    (harmonic : ∀ start ∈ Icc (exp ((3 / 32) * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))),
      reciprocalPrimeMass start (exp ((21 / 80) * log (N : ℝ))) ≤
        log (log (exp ((21 / 80) * log (N : ℝ)))) - log (log start) + harmonicFee) :
    let fee := (harmonicFee + (2 / 3) * (1 / (exp ((3 / 32) * log (N : ℝ)) - 1))) / 2
    (∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + fee) ∧
    (∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + fee) := by
  have openBound {start : ℝ}
      (member : start ∈ Icc (exp ((3 / 32) * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ)))) :=
    centralOpenReciprocalMass_le_twoThirds cutoffLarge member.1 member.2 (harmonic start member)
  exact centralMarkedPrimeMeasure_suffixes_of_raw lengthPositive (fun _ => openBound)
    (fun _ member => centralClosedReciprocalMass_le_of_open ((by norm_num : (1 : ℝ) < 2).trans_le cutoffLarge)
      member.1 member.2 (fun _ => openBound))

#print axioms centralMarkedPrimeMeasure_suffixes_of_harmonic
#print axioms centralMarkedPrimeMeasure_suffixes_of_harmonic_twoThirds

end
end UnifiedSievePilot
