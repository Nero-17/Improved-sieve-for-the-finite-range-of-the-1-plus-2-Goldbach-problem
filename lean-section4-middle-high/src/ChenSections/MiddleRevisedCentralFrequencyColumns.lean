import ChenSections.Section4SpectralWindow
import ChenSections.SectionFourQuadraticColumns

namespace ChenSections.MiddleRevised

open ChenMiddle.Conversion ChenSections.Section4Spectrum LowerSwitchedProofMellin
open ChenSections.SectionFour.QuadraticMellin Real
open scoped BigOperators

noncomputable section

/-- The short hat `M` in the common-frequency estimate. -/
def commonFrequencyShortWindow {L : ℝ} (lengthLower : 90 ≤ L) : Window where
  left := 3 / 32 * L - 1 / 80
  first := 3 / 32 * L
  last := (1 - 2 * (31 / 96)) * L
  right := (1 - 2 * (31 / 96)) * L + 1
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

/-- The long hat `H`, with both ramps of width `(65/192 − 31/96) * L`. -/
def commonFrequencyLongWindow {L : ℝ} (lengthLower : 90 ≤ L) : Window where
  left := 31 / 96 * L
  first := 65 / 192 * L
  last := (1 - 3 / 32 - 31 / 96) * L + 1 / 80
  right := (1 - 3 / 32 - 31 / 96) * L + 1 / 80 + (65 / 192 - 31 / 96) * L
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

/-- The long hat `K`, with the same falling ramp as `H`. -/
def commonFrequencyUpperWindow {L : ℝ} (lengthLower : 90 ≤ L) : Window where
  left := ((1 - 3 / 32) * L + 1 / 80) / 2
  first := ((1 - 3 / 32) * L + 1 / 80) / 2 + 1 / 5
  last := (commonFrequencyLongWindow lengthLower).last
  right := (commonFrequencyLongWindow lengthLower).right
  positive := by linarith
  lower := by linarith
  plateau := by dsimp [commonFrequencyLongWindow]; linarith
  upper := (commonFrequencyLongWindow lengthLower).upper

private theorem commonFrequency_ramp_nonneg (window : Window) (x : ℝ) : 0 ≤ window.ramp x :=
  le_max_left _ _

private theorem commonFrequency_ramp_eq_fall {window : Window} {x : ℝ}
    (afterRise : window.first ≤ x) :
    window.ramp x = max 0 (min 1 ((window.right - x) / (window.right - window.last))) := by
  have rise : 1 ≤ (x - window.left) / (window.first - window.left) :=
    (one_le_div (sub_pos.mpr window.lower)).2 (sub_le_sub_right afterRise _)
  rw [Window.ramp, ← min_assoc, min_eq_left rise]

private theorem commonFrequency_upper_first_le {L : ℝ} (lengthLower : 90 ≤ L) :
    (commonFrequencyLongWindow lengthLower).first ≤ (commonFrequencyUpperWindow lengthLower).left := by
  dsimp [commonFrequencyLongWindow, commonFrequencyUpperWindow]
  linarith

theorem commonFrequency_upperRamp_le_longRamp {L : ℝ} (lengthLower : 90 ≤ L) (x : ℝ) :
    (commonFrequencyUpperWindow lengthLower).ramp x ≤ (commonFrequencyLongWindow lengthLower).ramp x := by
  by_cases before : x ≤ (commonFrequencyUpperWindow lengthLower).left
  · rw [(commonFrequencyUpperWindow lengthLower).left_zero before]
    exact commonFrequency_ramp_nonneg _ _
  · rw [commonFrequency_ramp_eq_fall
      ((commonFrequency_upper_first_le lengthLower).trans (lt_of_not_ge before).le)]
    unfold Window.ramp
    exact max_le_max le_rfl (min_le_min_left _ (min_le_right _ _))

theorem commonFrequency_longDifference_zero_after {L : ℝ} (lengthLower : 90 ≤ L) {x : ℝ}
    (after : (commonFrequencyUpperWindow lengthLower).first ≤ x) :
    (commonFrequencyLongWindow lengthLower).ramp x -
      (commonFrequencyUpperWindow lengthLower).ramp x = 0 := by
  have afterLong := (commonFrequency_upper_first_le lengthLower).trans
    ((commonFrequencyUpperWindow lengthLower).lower.le.trans after)
  rw [commonFrequency_ramp_eq_fall afterLong, commonFrequency_ramp_eq_fall after]
  exact sub_self _

/-- The threshold `F` for the conductor split, expressed using `L = log N`. -/
def commonFrequencyCut (L : ℝ) : ℝ := 4 / 5 * exp ((1 - 3 / 32) / 4 * L)

theorem commonFrequency_upperFirst_exp_lt {L : ℝ} (lengthLower : 90 ≤ L) :
    exp (commonFrequencyUpperWindow lengthLower).first < 2 * commonFrequencyCut L ^ 2 := by
  have logLower := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (32 / 25 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at logLower
  have narrow : exp ((1 : ℝ) / 160 + 1 / 5) < 32 / 25 := by
    rw [← Real.exp_log (show (0 : ℝ) < 32 / 25 by norm_num)]
    apply Real.exp_lt_exp.mpr
    norm_num at logLower ⊢
    linarith
  have squareExp : (exp ((1 - 3 / 32) / 4 * L)) ^ 2 = exp ((1 - 3 / 32) * L / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = exp ((1 - 3 / 32) * L / 2) * exp (1 / 160 + 1 / 5) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [commonFrequencyUpperWindow]
      ring
    _ < exp ((1 - 3 / 32) * L / 2) * (32 / 25) :=
      mul_lt_mul_of_pos_left narrow (Real.exp_pos _)
    _ = _ := by rw [commonFrequencyCut, mul_pow, squareExp]; ring

/-- Every nonzero `H − K` coefficient lies in the interval for the separated large sieve. -/
theorem commonFrequency_longDifference_support {L p : ℝ} (lengthLower : 90 ≤ L) (pPos : 0 < p)
    (nonzero : (commonFrequencyLongWindow lengthLower).ramp (log p) -
      (commonFrequencyUpperWindow lengthLower).ramp (log p) ≠ 0) :
    exp (31 / 96 * L) < p ∧ p < 2 * commonFrequencyCut L ^ 2 := by
  have afterLeft : (commonFrequencyLongWindow lengthLower).left < log p := by
    by_contra! before
    have beforeUpper : log p ≤ (commonFrequencyUpperWindow lengthLower).left := before.trans
      ((commonFrequencyLongWindow lengthLower).lower.le.trans (commonFrequency_upper_first_le lengthLower))
    exact nonzero (by rw [Window.left_zero _ before, Window.left_zero _ beforeUpper, sub_zero])
  have beforeUpper : log p < (commonFrequencyUpperWindow lengthLower).first := by
    by_contra! after
    exact nonzero (commonFrequency_longDifference_zero_after lengthLower after)
  constructor
  · simpa [commonFrequencyLongWindow, Real.exp_log pPos] using Real.exp_lt_exp.mpr afterLeft
  · rw [← Real.exp_log pPos]
    exact (Real.exp_lt_exp.mpr beforeUpper).trans (commonFrequency_upperFirst_exp_lt lengthLower)

private theorem commonFrequency_profile_eq_zero_of_log_sum_ge {N q p t : ℝ}
    (NPos : 0 < N) (qPos : 0 < q) (pPos : 0 < p) (tPos : 0 < t)
    (above : log N ≤ log q + log p + log t) :
    quadraticProfile (log N) 4 (q * p * t / N) = 0 := by
  have productPos := mul_pos (mul_pos qPos pPos) tPos
  have productGe : N ≤ q * p * t := (Real.log_le_log_iff NPos productPos).mp (by
    rw [Real.log_mul (mul_pos qPos pPos).ne' tPos.ne', Real.log_mul qPos.ne' pPos.ne']
    exact above)
  rcases eq_or_lt_of_le ((one_le_div NPos).2 productGe) with atOne | aboveOne
  · rw [← atOne]
    norm_num [quadraticProfile, ChenSections.SectionFourPrincipal.quadraticWeight]
  · simp [quadraticProfile, not_le_of_gt aboveOne]

/-- The two upper hats cannot contribute on the support of the quartic switched weight. -/
theorem commonFrequency_short_upper_upper_eq_zero {N q p t : ℝ} (lengthLower : 90 ≤ log N)
    (NPos : 0 < N) (qPos : 0 < q) (pPos : 0 < p) (tPos : 0 < t) :
    (commonFrequencyShortWindow lengthLower).ramp (log q) *
      (commonFrequencyUpperWindow lengthLower).ramp (log p) *
      (commonFrequencyUpperWindow lengthLower).ramp (log t) *
      quadraticProfile (log N) 4 (q * p * t / N) = 0 := by
  let short := commonFrequencyShortWindow lengthLower
  let upper := commonFrequencyUpperWindow lengthLower
  change short.ramp (log q) * upper.ramp (log p) * upper.ramp (log t) * _ = 0
  by_cases shortLeft : log q ≤ short.left
  · simp [short.left_zero shortLeft]
  by_cases firstLeft : log p ≤ upper.left
  · simp [upper.left_zero firstLeft]
  by_cases secondLeft : log t ≤ upper.left
  · simp [upper.left_zero secondLeft]
  have above : log N ≤ log q + log p + log t := by
    have shortLower := (lt_of_not_ge shortLeft).le
    have firstLower := (lt_of_not_ge firstLeft).le
    have secondLower := (lt_of_not_ge secondLeft).le
    dsimp [short, upper, commonFrequencyShortWindow, commonFrequencyUpperWindow] at shortLower firstLower secondLower
    linarith
  rw [commonFrequency_profile_eq_zero_of_log_sum_ge NPos qPos pPos tPos above, mul_zero]

/-- A short prime beyond its mean-square cap contributes zero with two long primes. -/
private theorem commonFrequency_short_beyond_cap_eq_zero {N q p t : ℝ}
    (NPos : 0 < N) (qPos : 0 < q) (pPos : 0 < p) (tPos : 0 < t)
    (shortAbove : (1 - 2 * (31 / 96)) * log N ≤ log q)
    (firstAbove : 31 / 96 * log N < log p) (secondAbove : 31 / 96 * log N < log t) :
    quadraticProfile (log N) 4 (q * p * t / N) = 0 :=
  commonFrequency_profile_eq_zero_of_log_sum_ge NPos qPos pPos tPos (by linarith)

private theorem commonFrequency_ambient_prime_pos {N p : ℕ}
    (member : p ∈ (Finset.range N).filter Nat.Prime) : 0 < p :=
  (Finset.mem_filter.mp member).2.pos

/-- The actual short-prime range used by the high-conductor mean square. -/
def commonFrequencyShortPrimes (N r : ℕ) : Finset ℕ :=
  ((Finset.range N).filter Nat.Prime).filter (fun p =>
    p.Coprime r ∧ log (p : ℝ) ≤ (1 - 2 * (31 / 96)) * log (N : ℝ))

/-- The actual prime interval containing the support of `H − K`. -/
def commonFrequencyLongDifferencePrimes (N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter Nat.Prime).filter (fun p =>
    exp (31 / 96 * log (N : ℝ)) < (p : ℝ) ∧ (p : ℝ) < 2 * commonFrequencyCut (log (N : ℝ)) ^ 2)

/-- On the actual ordered prime sum, long-prime symmetry replaces `MHH` by
`M(H − K)(H + K)`. The short cap and the finite `H − K` interval can then be imposed
before the Mellin transform. -/
theorem commonFrequency_high_sum_eq {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (NPos : 0 < N)
    (r : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    let primes := (Finset.range N).filter Nat.Prime
    let short (p : ℕ) : ℂ := ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
    let long (p : ℕ) : ℂ := ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
    let upper (p : ℕ) : ℂ := ((commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
    let radial (q p t : ℕ) : ℂ := (quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℂ)
    (∑ q ∈ primes.filter (fun p => p.Coprime r), ∑ p ∈ primes, ∑ t ∈ primes,
        short q * long p * long t * radial q p t) =
      ∑ q ∈ commonFrequencyShortPrimes N r, ∑ p ∈ commonFrequencyLongDifferencePrimes N,
        ∑ t ∈ primes, short q * (long p - upper p) * (long t + upper t) * radial q p t := by
  intro primes short long upper radial
  have NRealPos : (0 : ℝ) < N := Nat.cast_pos.mpr NPos
  have primePos (p : ℕ) (member : p ∈ primes) : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (commonFrequency_ambient_prime_pos member)
  have symmetric (q p t : ℕ) : radial q p t = radial q t p := by
    dsimp [radial]
    rw [show (q : ℝ) * p * t = q * t * p by ring]
  have symmetry (q p t : ℕ) :
      short q * (long p - upper p) * (long t + upper t) * radial q p t =
        short q * long p * long t * radial q p t + short q * long p * upper t * radial q p t -
          short q * upper p * long t * radial q p t - short q * upper p * upper t * radial q p t := by
    ring
  have rearrange (q : ℕ) (qMember : q ∈ primes) :
      (∑ p ∈ primes, ∑ t ∈ primes, short q * long p * long t * radial q p t) =
        ∑ p ∈ primes, ∑ t ∈ primes, short q * (long p - upper p) * (long t + upper t) * radial q p t := by
    have cross : (∑ p ∈ primes, ∑ t ∈ primes, short q * upper p * long t * radial q p t) =
        ∑ p ∈ primes, ∑ t ∈ primes, short q * long p * upper t * radial q p t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro t _
      rw [symmetric q t p]
      ring
    have bothUpper : (∑ p ∈ primes, ∑ t ∈ primes, short q * upper p * upper t * radial q p t) = 0 := by
      refine Finset.sum_eq_zero (fun p pMember => Finset.sum_eq_zero (fun t tMember => ?_))
      calc
        _ = χ q * χ p * χ t *
              ((commonFrequencyShortWindow lengthLower).ramp (log (q : ℝ)) *
                (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) *
                (commonFrequencyUpperWindow lengthLower).ramp (log (t : ℝ)) *
                quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℝ) := by
          dsimp [short, upper, radial]
          push_cast
          ring
        _ = 0 := by
          rw [commonFrequency_short_upper_upper_eq_zero lengthLower NRealPos (primePos q qMember)
            (primePos p pMember) (primePos t tMember), Complex.ofReal_zero, mul_zero]
    simp_rw [symmetry, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [cross, bothUpper, sub_zero, add_sub_cancel_right]
  have shortTrim (q : ℕ) (qMember : q ∈ primes)
      (above : (1 - 2 * (31 / 96)) * log (N : ℝ) ≤ log (q : ℝ)) :
      (∑ p ∈ primes, ∑ t ∈ primes, short q * long p * long t * radial q p t) = 0 := by
    refine Finset.sum_eq_zero (fun p pMember => Finset.sum_eq_zero (fun t tMember => ?_))
    by_cases first : log (p : ℝ) ≤ 31 / 96 * log (N : ℝ)
    · have zero : long p = 0 := by
        dsimp [long]
        rw [(commonFrequencyLongWindow lengthLower).left_zero first, Complex.ofReal_zero, zero_mul]
      rw [zero, mul_zero, zero_mul, zero_mul]
    by_cases last : log (t : ℝ) ≤ 31 / 96 * log (N : ℝ)
    · have zero : long t = 0 := by
        dsimp [long]
        rw [(commonFrequencyLongWindow lengthLower).left_zero last, Complex.ofReal_zero, zero_mul]
      rw [zero, mul_zero, zero_mul]
    have zero : radial q p t = 0 := by
      dsimp [radial]
      rw [commonFrequency_short_beyond_cap_eq_zero NRealPos (primePos q qMember)
        (primePos p pMember) (primePos t tMember) above (lt_of_not_ge first) (lt_of_not_ge last),
        Complex.ofReal_zero]
    rw [zero, mul_zero]
  calc
    _ = ∑ q ∈ commonFrequencyShortPrimes N r, ∑ p ∈ primes, ∑ t ∈ primes,
          short q * long p * long t * radial q p t := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q member
        obtain ⟨ambient, coprime, _⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨ambient, coprime⟩
      · intro q member outside
        obtain ⟨ambient, coprime⟩ := Finset.mem_filter.mp member
        have above : ¬ log (q : ℝ) ≤ (1 - 2 * (31 / 96)) * log (N : ℝ) := fun below =>
          outside (Finset.mem_filter.mpr ⟨ambient, coprime, below⟩)
        exact shortTrim q ambient (lt_of_not_ge above).le
    _ = ∑ q ∈ commonFrequencyShortPrimes N r, ∑ p ∈ primes, ∑ t ∈ primes,
          short q * (long p - upper p) * (long t + upper t) * radial q p t :=
      Finset.sum_congr rfl (fun q member => rearrange q (Finset.mem_filter.mp member).1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p pMember outside
      have weightsEqual : long p - upper p = 0 := by
        have rampZero : (commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
            (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) = 0 := by
          by_contra nonzero
          exact outside (Finset.mem_filter.mpr ⟨pMember,
            commonFrequency_longDifference_support lengthLower (primePos p pMember) nonzero⟩)
        have castZero := congrArg Complex.ofReal rampZero
        rw [Complex.ofReal_sub, Complex.ofReal_zero] at castZero
        dsimp [long, upper]
        rw [← sub_mul, castZero, zero_mul]
      simp [weightsEqual]

/-- Mellin inversion for the actual high-conductor columns, with the ordered coefficient `1/4`. -/
theorem commonFrequency_high_mellin {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (NPos : 0 < N)
    (r : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    let primes := (Finset.range N).filter Nat.Prime
    let short (p : ℕ) : ℂ := ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
    let long (p : ℕ) : ℂ := ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
    let upper (p : ℕ) : ℂ := ((commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
    (1 / 4 : ℂ) * (∑ q ∈ primes.filter (fun p => p.Coprime r), ∑ p ∈ primes, ∑ t ∈ primes,
        short q * long p * long t * (quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℂ)) =
      (1 / 4 : ℂ) * ((1 / (2 * Real.pi) : ℝ) • ∫ frequency : ℝ,
        transform (log (N : ℝ)) (critical frequency) *
          ((N : ℂ) ^ (critical frequency) * column (commonFrequencyShortPrimes N r) short (critical frequency) *
            column (commonFrequencyLongDifferencePrimes N) (fun p => long p - upper p) (critical frequency) *
            column primes (fun p => long p + upper p) (critical frequency))) := by
  intro primes short long upper
  rw [show (∑ q ∈ primes.filter (fun p => p.Coprime r), ∑ p ∈ primes, ∑ t ∈ primes,
      short q * long p * long t * (quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℂ)) = _ from
    commonFrequency_high_sum_eq lengthLower NPos r χ]
  congr 1
  have inverted := triple_columns (commonFrequencyShortPrimes N r) (commonFrequencyLongDifferencePrimes N)
    primes short (fun p => long p - upper p) (fun p => long p + upper p)
    ((by norm_num : (43 : ℝ) ≤ 90).trans lengthLower) (Nat.cast_pos.mpr NPos)
    (fun _ member => commonFrequency_ambient_prime_pos (Finset.mem_filter.mp member).1)
    (fun _ member => commonFrequency_ambient_prime_pos (Finset.mem_filter.mp member).1)
    (fun _ member => commonFrequency_ambient_prime_pos member)
  simpa only [Complex.ofReal_natCast] using inverted

#print axioms commonFrequency_longDifference_support
#print axioms commonFrequency_short_upper_upper_eq_zero
#print axioms commonFrequency_high_sum_eq
#print axioms commonFrequency_high_mellin

end

end ChenSections.MiddleRevised
