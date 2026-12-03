import SprintCentralOrdinaryCutoffRamp
import SprintCentralVolumeReciprocal
import SprintTailOrdinaryCutoffPrice

namespace UnifiedSievePilot

open Real Finset ChenSections.MiddleRevised
open scoped Classical

open private quotientExcess quotientFull quotientExcess_zero from SprintTailOrdinaryCutoffPrice
open private centralVolume_reciprocal_difference from SprintCentralVolumeReciprocal

noncomputable section

private theorem centralOrdinary_cutoffPrimeWindow {cutoff radius : ℝ} (cutoffNonnegative : 0 ≤ cutoff) :
    sprintTailOrdinaryAboveCutoffPrimes radius cutoff = (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime := by
  ext p
  unfold sprintTailOrdinaryAboveCutoffPrimes
  simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Ioc]
  rw [← Nat.floor_lt cutoffNonnegative]
  tauto

private theorem centralOrdinary_cutoffPrimeShift_le {cutoff radius : ℝ}
    (cutoffLarge : 201 ≤ cutoff) (ordered : cutoff ≤ radius) :
    (∑ p ∈ (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime,
      (1 / ((p : ℝ) - 2) - 1 / (p : ℝ))) ≤ (201 / 100) / (⌊cutoff⌋₊ : ℝ) := by
  have safe : 201 ≤ ⌊cutoff⌋₊ := Nat.le_floor (by exact_mod_cast cutoffLarge)
  let primes := (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime
  have term (p : ℕ) (member : p ∈ primes) :
      (1 : ℝ) / ((p : ℝ) - 2) - 1 / (p : ℝ) ≤
        (201 / 100) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    have lower := (mem_Ioc.mp (mem_filter.mp member).1).1
    linarith only [centralVolume_reciprocal_difference (by omega : 202 ≤ p)]
  have gross := highSquareGross_oneOverSub_le_oneOver (weight := fun _ => 1)
    (show 0 < ⌊cutoff⌋₊ by omega) (Nat.floor_mono ordered) (by simp)
  change (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) - 1)) ≤
    (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) + 1 / (⌊cutoff⌋₊ : ℝ) at gross
  have summed := sum_le_sum term
  rw [← mul_sum] at summed
  simp_rw [sum_sub_distrib] at summed
  have raw : (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) - 1)) -
      (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) ≤ 1 / (⌊cutoff⌋₊ : ℝ) := by linarith only [gross]
  have scaled := mul_le_mul_of_nonneg_left raw (by norm_num : (0 : ℝ) ≤ 201 / 100)
  rw [sum_sub_distrib]
  exact summed.trans (scaled.trans_eq (mul_one_div _ _))

/-- Contribution of the squarefree divisors having at least one
nonunit quotient after removal of a prime above the physical cutoff. -/
def centralOrdinaryCutoffNonunit (radius cutoff : ℝ) : ℝ :=
  ∑ p ∈ sprintTailOrdinaryAboveCutoffPrimes radius cutoff,
    (1 / ((p : ℝ) - 2)) * quotientExcess (radius / p)

/-- Retain the uniform Selberg subtraction on every omitted prime itself.
The remaining positive quotient terms are separated for the larger radii. -/
theorem centralOrdinary_cutoffNormalizer_loss {cutoff radius fee : ℝ}
    (cutoffLarge : 201 ≤ cutoff) (ordered : cutoff ≤ radius)
    (harmonic : ∀ x ∈ Set.Icc cutoff radius,
      reciprocalPrimeMass cutoff x ≤ log (log x) - log (log cutoff) + fee) :
    sprintChordSquareNormalizer radius radius - sprintChordSquareNormalizer radius cutoff ≤
      (log radius - log cutoff - 1 + cutoff / radius) / log cutoff + fee * (1 - cutoff / radius) +
        (201 / 100) / (⌊cutoff⌋₊ : ℝ) + centralOrdinaryCutoffNonunit radius cutoff := by
  let uncut := sprintChordSquareSupport radius radius
  let retained := sprintChordSquareSupport radius cutoff
  let omitted := uncut \ retained
  let primes := sprintTailOrdinaryAboveCutoffPrimes radius cutoff
  have cutoffPositive : 0 < cutoff := by linarith only [cutoffLarge]
  have radiusPositive := cutoffPositive.trans_le ordered
  have included : retained ⊆ uncut := sprintChordSquareSupport_mono le_rfl ordered
  have supporting (p : ℕ) (member : p ∈ primes) : p.Prime ∧ cutoff < (p : ℝ) ∧ (p : ℝ) ≤ radius := by
    obtain ⟨within, prime, above⟩ := mem_filter.mp member
    exact ⟨prime, above, (Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp within))⟩
  have primeIncluded : primes ⊆ omitted := by
    intro p member
    obtain ⟨prime, above, below⟩ := supporting p member
    have large : 5 < p := by exact_mod_cast (by linarith only [above, cutoffLarge] : (5 : ℝ) < p)
    have coprime : p.Coprime 30 := prime.coprime_iff_not_dvd.mpr (by
      intro divides
      have factor := Nat.mem_primeFactors.mpr ⟨prime, divides, by decide⟩
      have fixed : (30 : ℕ).primeFactors = {2, 3, 5} := by decide +kernel
      rw [fixed] at factor
      simp only [mem_insert, mem_singleton] at factor
      omega)
    refine mem_sdiff.mpr ⟨sprintTailOrdinarySquareSupport_of_bound prime.squarefree coprime below, ?_⟩
    intro kept
    have incompatible := (mem_filter.mp kept).2.2.2 p (by rw [prime.primeFactors]; simp)
    exact (not_le_of_gt above) incompatible
  have cardinal : (primes.card : ℝ) ≤ (omitted.card : ℝ) :=
    Nat.cast_le.mpr (card_le_card primeIncluded)
  have decomposition :
      sprintChordSquareNormalizer radius radius - sprintChordSquareNormalizer radius cutoff =
        sprintTailOrdinaryOmittedSquareMass radius cutoff - (omitted.card : ℝ) / radius := by
    have add := sum_sdiff (f := sprintChordSquareCoefficient radius) included
    change (∑ index ∈ omitted, _) + sprintChordSquareNormalizer radius cutoff =
      sprintChordSquareNormalizer radius radius at add
    unfold sprintTailOrdinaryOmittedSquareMass
    change _ = (∑ index ∈ omitted, 1 / sprintChordSquareFactor index) - (omitted.card : ℝ) / radius
    rw [← add, add_sub_cancel_right]
    unfold sprintChordSquareCoefficient
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div]
  have raw := sprintTailOrdinaryOmittedSquareMass_le_primeColumns radiusPositive
    (show (7 : ℝ) ≤ cutoff by linarith only [cutoffLarge])
  have columnSplit :
      (∑ p ∈ primes, (1 / ((p : ℝ) - 2)) * ∑ index ∈ sprintChordSquareSupport (radius / p) (radius / p),
        1 / sprintChordSquareFactor index) - (primes.card : ℝ) / radius =
      (∑ p ∈ primes, (1 / ((p : ℝ) - 2) - 1 / radius)) + centralOrdinaryCutoffNonunit radius cutoff := by
    have split (p : ℕ) (member : p ∈ primes) :
        (∑ index ∈ sprintChordSquareSupport (radius / p) (radius / p), 1 / sprintChordSquareFactor index) =
          1 + quotientExcess (radius / p) := by
      have info := supporting p member
      exact quotientFull ((one_le_div (Nat.cast_pos.mpr info.1.pos)).mpr info.2.2)
    unfold centralOrdinaryCutoffNonunit
    change _ = _ + ∑ p ∈ primes, 1 / ((p : ℝ) - 2) * quotientExcess (radius / p)
    have expanded := sum_congr (s₁ := primes) rfl (fun (p : ℕ) member => congrArg
      (fun x : ℝ => (1 / ((p : ℝ) - 2)) * x) (split p member))
    rw [expanded, sum_sub_distrib]
    simp only [mul_add, mul_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
    ring
  rw [decomposition]
  apply (sub_le_sub raw (div_le_div_of_nonneg_right cardinal radiusPositive.le)).trans
  change _ - (primes.card : ℝ) / radius ≤ _
  rw [columnSplit]
  have primeWindow : primes = (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime :=
    centralOrdinary_cutoffPrimeWindow cutoffPositive.le
  rw [primeWindow]
  have ramp := centralOrdinary_cutoffRamp_le (show (1 : ℝ) < cutoff by linarith only [cutoffLarge]) ordered harmonic
  have shifted := centralOrdinary_cutoffPrimeShift_le cutoffLarge ordered
  have sumSplit :
      (∑ p ∈ (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime, (1 / ((p : ℝ) - 2) - 1 / radius)) =
        (∑ p ∈ (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime, (1 / (p : ℝ) - 1 / radius)) +
        (∑ p ∈ (Ioc ⌊cutoff⌋₊ ⌊radius⌋₊).filter Nat.Prime, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p _ => by ring)
  linarith only [ramp, shifted, sumSplit]

theorem centralOrdinaryCutoffNonunit_eq_zero {cutoff radius : ℝ} (cutoffPositive : 0 < cutoff)
    (radiusBound : radius ≤ 7 * cutoff) :
    centralOrdinaryCutoffNonunit radius cutoff = 0 := by
  unfold centralOrdinaryCutoffNonunit
  apply sum_eq_zero
  intro p member
  obtain ⟨within, prime, above⟩ := mem_filter.mp member
  have pPositive : 0 < (p : ℝ) := Nat.cast_pos.mpr prime.pos
  have radiusPositive : 0 < radius := by
    by_contra! radiusNonpositive
    rw [Nat.floor_of_nonpos radiusNonpositive] at within
    have atMost := mem_range.mp within
    have atLeast := prime.two_le
    omega
  have below := (Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp within))
  have lower : 1 ≤ radius / (p : ℝ) := (one_le_div pPositive).mpr below
  have upper : radius / (p : ℝ) < 7 := (div_lt_iff₀ pPositive).mpr (by linarith only [radiusBound, above])
  rw [quotientExcess_zero lower upper, mul_zero]

#print axioms centralOrdinary_cutoffNormalizer_loss
#print axioms centralOrdinaryCutoffNonunit_eq_zero

end
end UnifiedSievePilot
