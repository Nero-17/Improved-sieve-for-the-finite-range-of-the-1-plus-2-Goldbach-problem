import SprintCentralAbelLowBudget
import SprintCentralAbelMertensNumber
import SprintCentralAbelFiniteEarly
import SprintCentralAbelFiniteMiddle
import SprintCentralAbelFiniteContinuation

namespace UnifiedSievePilot

open ChenSections ChenSections.SectionFour ChenSections.LowerRowProof MeasureTheory Real Set

noncomputable section

private theorem centralHarmonicPrefixBefore_le_prefix {x : ℝ} (nonnegative : 0 ≤ x) :
    shortReciprocalPrefixBefore x ≤ centralHarmonicPrefix x := by
  unfold shortReciprocalPrefixBefore centralHarmonicPrefix
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro prime member
    obtain ⟨before, isPrime⟩ := Finset.mem_filter.mp member
    have beforeX : (prime : ℝ) < x := lt_of_not_ge fun above =>
      (not_le_of_gt (Finset.mem_Iio.mp before)) (Nat.ceil_le.mpr above)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff nonnegative).mpr beforeX.le⟩, isPrime⟩
  · intro prime _ _
    positivity

/-- Directed short-prime data and signed θ continuation yield the actual
one-sided Mertens discrepancy throughout the central ordinary low bands. -/
theorem centralHarmonicPrefix_low_defect_ge [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 4559 ≤ x) :
    -(0.000222 : ℝ) ≤ centralHarmonicPrefix x - log (log x) - meisselMertensConstant := by
  have prefixCompare := centralHarmonicPrefixBefore_le_prefix
    ((by norm_num : (0 : ℝ) ≤ 4559).trans lower)
  rcases le_or_gt x 24588 with first | later
  · linarith only [centralShortPrefixBefore_positive lower first, centralMertensConstant_le, prefixCompare]
  rcases le_or_gt x 592900 with second | laterStill
  · have defect := UpperShortMiddleCertificate.middleShortPrefixBefore_defect_ge
      ((by norm_num : (24587 : ℝ) ≤ 24588).trans later.le) second
    linarith only [defect, centralMertensConstant_le, prefixCompare]
  rcases le_or_gt x ((10 : ℝ)^9) with continuation | analytic
  · exact centralHarmonicPrefix_continuation_defect_ge laterStill.le continuation
  exact (by norm_num : -(0.000222 : ℝ) ≤ -0.00015).trans
    (centralHarmonicPrefix_wide_defect_ge ((by norm_num : (2500000 : ℝ) ≤ 10^9).trans analytic.le))

def centralAbelLowFee (length : ℝ) : ℝ :=
  (0.000222 + 0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) +
    (2 / 3) * (1 / (exp ((3 / 32) * length) - 1))) / 2

theorem centralAbelLowFee_nonneg {length : ℝ} (lower : 90 ≤ length) :
    0 ≤ centralAbelLowFee length := by
  unfold centralAbelLowFee
  have positive : 0 < length := by linarith only [lower]
  have denominator : 0 < exp ((3 / 32) * length) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  positivity

/-- Exact physical open and closed suffixes in the ordinary low mark range,
at the uniform directed-and-analytic reciprocal cost. -/
theorem centralMarkedPrimeMeasure_low_suffixes [GeneralizedRiemannHypothesis]
    {N : ℕ} (lower : 90 ≤ log (N : ℝ)) :
    (∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + centralAbelLowFee (log (N : ℝ))) ∧
    (∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + centralAbelLowFee (log (N : ℝ))) := by
  have cutoff : (4559 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
    apply (log_le_iff_le_exp (by norm_num)).mp
    linarith only [centralShortGate_log_lower lower, lower]
  exact centralMarkedPrimeMeasure_suffixes_of_harmonic_twoThirds (by linarith only [lower])
    ((by norm_num : (2 : ℝ) ≤ 4559).trans cutoff)
    (fun start member => centralHarmonic_low_suffix_le lower member.2
      (centralHarmonicPrefix_low_defect_ge (cutoff.trans member.1)))

#print axioms centralHarmonicPrefix_low_defect_ge
#print axioms centralMarkedPrimeMeasure_low_suffixes

end
end UnifiedSievePilot
