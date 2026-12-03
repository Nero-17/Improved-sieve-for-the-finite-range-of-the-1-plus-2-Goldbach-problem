import SprintTailSwitchedSmoothExpansion
import ChenSections.MiddleRevisedCentralFrequencyLowPrime
import ChenSections.MiddleRevisedCentralSelbergDecomposition

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.MiddleRevised
open scoped Classical

noncomputable section

/-- The historical low value is exactly the smoothed cubic prime sum, with
the common factor L separated. The same prime sum supplies the high
Mellin value after factoring its two long columns. -/
theorem sprintTailSwitched_smoothWeight_eq_lowValue {N radius modulus : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (pair : UpperSwitchSelbergPair) (admissible : pair.IsAdmissible N (radius : ℝ))
    (χ : DirichletCharacter ℂ modulus) :
    let primes := (range N).filter Nat.Prime
    (∑ triple ∈ primes ×ˢ (primes ×ˢ primes),
      let input := triple.1 * triple.2.1 * triple.2.2
      (sprintTailSwitchedSmoothWeight lower triple : ℂ) * χ input *
        (if input.Coprime pair.r then 1 else 0)) =
      ((log (N : ℝ) : ℝ) : ℂ) * commonFrequencyLowPrimeValue lower pair.r χ := by
  intro primes
  let short := commonFrequencyShortWindow lower
  let long := commonFrequencyLongWindow lower
  let term (q p t : ℕ) := (short.ramp (log (q : ℝ)) : ℂ) * χ (q : ℕ) *
    ((long.ramp (log (p : ℝ)) : ℂ) * χ (p : ℕ)) *
    ((long.ramp (log (t : ℝ)) : ℂ) * χ (t : ℕ)) *
    (quadraticProfile (log (N : ℝ)) 4 ((q : ℝ) * p * t / N) : ℂ)
  have equivalentMask (q p t : ℕ) (pMember : p ∈ primes) (tMember : t ∈ primes)
      (nonzero : sprintTailSwitchedSmoothWeight lower (q,p,t) ≠ 0) (qMember : q ∈ primes) :
      (q * p * t).Coprime pair.r ↔ q.Coprime pair.r := by
    have qPrime := (mem_filter.mp qMember).2
    have pPrime := (mem_filter.mp pMember).2
    have tPrime := (mem_filter.mp tMember).2
    obtain ⟨_, pAbove, tAbove, _, _⟩ := sprintTailSwitched_smoothWeight_support lower NPositive radiusBelow
      qPrime pPrime tPrime nonzero
    exact upperSwitchSelbergPrincipalMask_product_iff (q := q) admissible pPrime tPrime
      (by exact_mod_cast pAbove) (by exact_mod_cast tAbove)
  have primeTerm (q p t : ℕ) :
      (sprintTailSwitchedSmoothWeight lower (q,p,t) : ℂ) * χ (q * p * t : ℕ) =
        ((log (N : ℝ) : ℝ) : ℂ) * (1 / 4 : ℂ) * term q p t := by
    unfold sprintTailSwitchedSmoothWeight term pilotPoissonPacketProfileWeight
    change _ = _
    have sameShort : sprintTailSwitchedOldShortHat lower = short := rfl
    have sameLong : sprintTailSwitchedOldLongHat lower = long := rfl
    rw [sameShort, sameLong]
    simp only [Prod.fst, Prod.snd, Nat.cast_mul, map_mul]
    push_cast
    ring
  change _ = ((log (N : ℝ) : ℝ) : ℂ) * ((1 / 4 : ℂ) *
    ∑ q ∈ primes.filter (fun q => q.Coprime pair.r), ∑ p ∈ primes, ∑ t ∈ primes, term q p t)
  have filterSum : (∑ q ∈ primes.filter (fun q => q.Coprime pair.r), ∑ p ∈ primes, ∑ t ∈ primes, term q p t) =
      ∑ q ∈ primes, if q.Coprime pair.r then (∑ p ∈ primes, ∑ t ∈ primes, term q p t) else 0 :=
    Finset.sum_filter _ _
  rw [filterSum, ← mul_assoc]
  simp only [mul_sum, sum_product]
  apply sum_congr rfl
  intro q qMember
  by_cases qUnit : q.Coprime pair.r
  · rw [if_pos qUnit]
    simp only [mul_sum]
    apply sum_congr rfl
    intro p pMember
    apply sum_congr rfl
    intro t tMember
    by_cases nonzero : sprintTailSwitchedSmoothWeight lower (q,p,t) ≠ 0
    · rw [if_pos ((equivalentMask q p t pMember tMember nonzero qMember).mpr qUnit), mul_one]
      exact primeTerm q p t
    · have zero := not_ne_iff.mp nonzero
      rw [← primeTerm q p t, zero]
      simp
  · rw [if_neg qUnit, mul_zero]
    apply sum_eq_zero
    intro p pMember
    apply sum_eq_zero
    intro t tMember
    by_cases nonzero : sprintTailSwitchedSmoothWeight lower (q,p,t) ≠ 0
    · rw [if_neg (fun h => qUnit ((equivalentMask q p t pMember tMember nonzero qMember).mp h)), mul_zero]
    · simp [not_ne_iff.mp nonzero]

#print axioms sprintTailSwitched_smoothWeight_eq_lowValue

end

end UnifiedSievePilot
