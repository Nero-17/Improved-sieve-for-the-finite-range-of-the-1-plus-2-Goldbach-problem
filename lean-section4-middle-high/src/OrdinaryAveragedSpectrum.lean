import OrdinaryPhysicalSpectrum
import OrdinaryStratifiedAverage

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped Classical

noncomputable section

def ordinaryPositiveMass (divisor : Finset ℕ) : ℝ :=
  ∏ p ∈ divisor, (1 - 2 * ordinaryPrimeDensity p)

def ordinaryPositiveLogMoment (divisor : Finset ℕ) : ℝ :=
  ∑ p ∈ divisor,
    ((1 - ordinaryPrimeDensity p) * Real.log (p : ℝ)) *
      ∏ q ∈ divisor.erase p, (1 - 2 * ordinaryPrimeDensity q)

/-- The logarithmic moment factor used in the directed integer table. -/
theorem ordinaryPositiveLogMoment_eq (divisor : Finset ℕ)
    (support : ∀ p ∈ divisor, 3 < p) :
    ordinaryPositiveLogMoment divisor = ordinaryPositiveMass divisor *
      ∑ p ∈ divisor, Real.log (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 3) := by
  unfold ordinaryPositiveLogMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p member
  have productSplit : ordinaryPositiveMass divisor = (1 - 2 * ordinaryPrimeDensity p) *
      ∏ q ∈ divisor.erase p, (1 - 2 * ordinaryPrimeDensity q) := by
    unfold ordinaryPositiveMass
    calc
      _ = ∏ q ∈ insert p (divisor.erase p), (1 - 2 * ordinaryPrimeDensity q) := by rw [Finset.insert_erase member]
      _ = _ := Finset.prod_insert (Finset.notMem_erase _ _)
  rw [productSplit]
  have primeLarge : (3 : ℝ) < p := by exact_mod_cast support p member
  have localPositive : 0 < (p : ℝ) - 1 := by linarith only [primeLarge]
  have remainingPositive : 0 < (p : ℝ) - 3 := by linarith only [primeLarge]
  unfold ordinaryPrimeDensity
  field_simp [localPositive.ne', remainingPositive.ne']
  ring

theorem ordinaryMarkedNormalizedLevel_le {length : ℝ} (positive : 0 < length)
    {mark : ℕ} (markPositive : 0 < mark) : ordinaryMarkedLevel length mark / length ≤ (19 / 40 : ℝ) := by
  unfold ordinaryMarkedLevel ordinaryUnmarkedLevel
  rw [sub_div, mul_div_cancel_right₀ _ positive.ne']
  exact sub_le_self _ (div_nonneg (Real.log_nonneg (by exact_mod_cast markPositive)) positive.le)

private theorem ordinary_acceptedFamily_weight (primes : Finset ℕ) (parity : OrdinaryParity)
    (label : ℕ → ℝ) (level : ℝ) (weight : Finset ℕ → ℝ) :
    ∑ d ∈ ordinaryAcceptedFamily primes parity label level, weight d =
      ∑ d ∈ primes.powerset, if ordinaryRosserPasses parity label level (d.sort (· ≥ ·)) then weight d else 0 := by
  simp only [ordinaryAcceptedFamily, Finset.sum_filter]

/-- After averaging the actual ordinary sieve, the absolute and logarithmic
conductor sums are finite positive divisor sums weighted by the real
acceptance probabilities. The same probability term serves both moments. -/
theorem ordinaryPilot_averagedConductorMoments {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (parity : OrdinaryParity) {level : ℝ} (levelBound : level ≤ 19 / 40) :
    let length := Real.log (number : ℝ)
    let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
    let label := fun sample p => ordinaryPhysicalLabel length (sieveSample primes sample) p / length
    let family := fun sample => ordinaryAcceptedFamily primes parity (label sample) level
    let μ := uniformLabelDraws primes
    let event := fun d : Finset ℕ => {sample : ↥primes → ℝ |
      ordinaryRosserPasses parity (label sample) level (d.sort (· ≥ ·))}
    (∫ sample, ∑ conductor ∈ primes.powerset,
        |ordinaryConductorPolynomial (family sample) conductor ordinaryPrimeDensity 1| *
        ∏ p ∈ conductor, (1 - ordinaryPrimeDensity p) ∂μ) =
      ∑ d ∈ primes.powerset, μ.real (event d) * ordinaryPositiveMass d ∧
    (∫ sample, ∑ conductor ∈ primes.powerset,
        |ordinaryConductorPolynomial (family sample) conductor ordinaryPrimeDensity 1| *
        ((∏ p ∈ conductor, (1 - ordinaryPrimeDensity p)) * ∑ p ∈ conductor, Real.log (p : ℝ)) ∂μ) =
      ∑ d ∈ primes.powerset, μ.real (event d) * ordinaryPositiveLogMoment d := by
  dsimp only
  let length := Real.log (number : ℝ)
  let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
  let label := fun sample p => ordinaryPhysicalLabel length (sieveSample primes sample) p / length
  let family := fun sample => ordinaryAcceptedFamily primes parity (label sample) level
  let μ := uniformLabelDraws primes
  let event := fun d : Finset ℕ => {sample : ↥primes → ℝ |
    ordinaryRosserPasses parity (label sample) level (d.sort (· ≥ ·))}
  have expand (sample : ↥primes → ℝ) (weight : Finset ℕ → ℝ) :
      ∑ d ∈ family sample, weight d = ∑ d ∈ primes.powerset, (event d).indicator (fun _ => weight d) sample := by
    rw [ordinary_acceptedFamily_weight primes parity (label sample) level weight]
    apply Finset.sum_congr rfl
    intro d _
    simp only [event, Set.indicator_apply, Set.mem_setOf_eq]
  have averageMoments (weight : Finset ℕ → ℝ) :
      (∫ sample, ∑ d ∈ family sample, weight d ∂μ) = ∑ d ∈ primes.powerset, μ.real (event d) * weight d := by
    simp_rw [expand]
    exact (ordinaryWeightedAcceptance_integral primes parity length level primes.powerset
      (fun d => d.sort (· ≥ ·)) weight).2
  have actual := (ordinaryDraws_unit_ae primes).mono (fun sample unit =>
    ordinaryPilot_actualConductorMoments numberPositive left right (sieveSample primes sample) unit parity levelBound)
  constructor
  · exact (integral_congr_ae (actual.mono (fun _ rules => rules.1))).trans (averageMoments ordinaryPositiveMass)
  · exact (integral_congr_ae (actual.mono (fun _ rules => rules.2))).trans (averageMoments ordinaryPositiveLogMoment)

#print axioms ordinaryPilot_averagedConductorMoments
#print axioms ordinaryPositiveLogMoment_eq

end

end UnifiedSievePilot
