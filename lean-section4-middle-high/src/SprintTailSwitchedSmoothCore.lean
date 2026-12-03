import SprintTailSwitchedHats
import SprintLowSwitchedBandPacket

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.Section4Spectrum ChenSections.SectionFourPrincipal
open scoped Classical

noncomputable section

def sprintTailSwitchedDenominator (radius q : ℕ) : ℝ :=
  switchedDivisorMass (switchedEligiblePrimes radius) radius -
    switchedDivisorMass (switchedEligiblePrimes radius) (radius / q) / ((q : ℝ) - 2)

/-- The true physical square with the common full Selberg denominator.
The short-prime exclusion is retained in its numerator. -/
def sprintTailSwitchedUniformSquare (N radius q p t : ℕ) : ℝ :=
  sprintTailSwitchedDenominator radius q ^ 2 * switchedPhysicalSquare N radius q p t /
    (switchedDivisorMass (switchedEligiblePrimes radius) radius) ^ 2

/-- Majorize the positive true square using the historical smooth short
and long hats before its signed expansion. -/
def sprintTailSwitchedSmoothTerm {N : ℕ} (lower : 90 ≤ log (N : ℝ))
    (radius : ℕ) (triple : ℕ × ℕ × ℕ) : ℝ :=
  let short := sprintTailSwitchedOldShortHat lower
  let long := sprintTailSwitchedOldLongHat lower
  pilotPoissonPacketProfileWeight N triple *
    (short.ramp (log (triple.1 : ℝ)) * long.ramp (log (triple.2.1 : ℝ)) *
      long.ramp (log (triple.2.2 : ℝ)) * switchedHeadIndicator N
        (N - triple.1 * triple.2.1 * triple.2.2)) / 4 *
    sprintTailSwitchedUniformSquare N radius triple.1 triple.2.1 triple.2.2

def sprintTailSwitchedSmoothCore {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ) : ℝ :=
  let primes := (range N).filter Nat.Prime
  switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList *
    ∑ triple ∈ primes ×ˢ (primes ×ˢ primes), sprintTailSwitchedSmoothTerm lower radius triple

private theorem sprintTailSwitched_window_nonneg (window : Window) (x : ℝ) : 0 ≤ window.ramp x :=
  le_max_left _ _

private theorem sprintTailSwitched_head_nonneg (N input : ℕ) : 0 ≤ switchedHeadIndicator N input := by
  unfold switchedHeadIndicator
  split <;> norm_num

private theorem sprintTailSwitched_profile_nonneg {N : ℕ} (lower : 90 ≤ log (N : ℝ))
    (triple : ℕ × ℕ × ℕ) : 0 ≤ pilotPoissonPacketProfileWeight N triple := by
  unfold pilotPoissonPacketProfileWeight
  have positive : 0 < log (N : ℝ) := (by norm_num : (0 : ℝ) < 90).trans_le lower
  apply mul_nonneg positive.le
  apply quadraticProfile_nonneg 4 positive
  have harmonic : harmonicPartial 4 = (25 / 12 : ℝ) := by norm_num [harmonicPartial, Finset.sum_range_succ]
  rw [harmonic]
  linarith only [lower]

private theorem sprintTailSwitched_smoothTerm_nonneg {N : ℕ} (lower : 90 ≤ log (N : ℝ))
    (radius : ℕ) (triple : ℕ × ℕ × ℕ) : 0 ≤ sprintTailSwitchedSmoothTerm lower radius triple := by
  have physical := switchedPhysicalSquare_nonnegative N radius triple.1 triple.2.1 triple.2.2
  have head := sprintTailSwitched_head_nonneg N (N - triple.1 * triple.2.1 * triple.2.2)
  have profile := sprintTailSwitched_profile_nonneg lower triple
  unfold sprintTailSwitchedSmoothTerm sprintTailSwitchedUniformSquare
  apply mul_nonneg _ (div_nonneg (mul_nonneg (sq_nonneg _) physical) (sq_nonneg _))
  apply div_nonneg (mul_nonneg profile _) (by norm_num)
  exact mul_nonneg (mul_nonneg (mul_nonneg (sprintTailSwitched_window_nonneg _ _)
    (sprintTailSwitched_window_nonneg _ _)) (sprintTailSwitched_window_nonneg _ _)) head

/-- The historical smooth short hat majorizes the true cutoff and short
attenuation at the nonnegative-square stage, where no signs have been lost. -/
theorem sprintTailSwitched_core_le_smooth {N radius : ℕ} {cap : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (capNonneg : 0 ≤ cap)
    (denominatorNonzero : ∀ triple ∈ switchedAmbientTriples N,
      sprintTailSwitchedDenominator radius triple.1 ≠ 0)
    (massNonzero : switchedDivisorMass (switchedEligiblePrimes radius) radius ≠ 0)
    (collision : ∀ triple ∈ switchedAmbientTriples N,
      sprintSwitchedExactCollision radius triple.1 ≤ cap) :
    switchedCoreScore N radius ≤ cap * sprintTailSwitchedSmoothCore lower radius := by
  let length := log (N : ℝ)
  have positive : 0 < length := by dsimp [length]; linarith only [lower]
  let short := sprintTailSwitchedOldShortHat lower
  let long := sprintTailSwitchedOldLongHat lower
  let primes := (range N).filter Nat.Prime
  let domain := primes ×ˢ (primes ×ˢ primes)
  let actual (triple : ℕ × ℕ × ℕ) := pilotPoissonPacketProfileWeight N triple *
    ((1 - revisedUpperLongWeight length triple.1 / 3) * revisedUpperLongWeight length triple.2.1 *
      revisedUpperLongWeight length triple.2.2 * switchedHeadIndicator N
        (N - triple.1 * triple.2.1 * triple.2.2)) / 4 *
    switchedPhysicalSquare N radius triple.1 triple.2.1 triple.2.2
  have included : switchedAmbientTriples N ⊆ domain := fun t member => (mem_filter.mp member).1
  have domination (triple : ℕ × ℕ × ℕ) (member : triple ∈ switchedAmbientTriples N) :
      actual triple ≤ cap * sprintTailSwitchedSmoothTerm lower radius triple := by
    rcases triple with ⟨q,p,t⟩
    by_cases pZero : revisedUpperLongWeight length p = 0
    · simpa [actual, pZero] using mul_nonneg capNonneg (sprintTailSwitched_smoothTerm_nonneg lower radius (q,p,t))
    by_cases tZero : revisedUpperLongWeight length t = 0
    · simpa [actual, tZero] using mul_nonneg capNonneg (sprintTailSwitched_smoothTerm_nonneg lower radius (q,p,t))
    obtain ⟨qLower, qUpper, _, _, longCaps⟩ := switchedPhysical_product_support positive member pZero tZero
    have qLe : log (q : ℝ) ≤ (1 - 2 * (31 / 96)) * length := by linarith only [qUpper]
    have shortOne : short.ramp (log (q : ℝ)) = 1 := sprintTailSwitched_oldShortHat_one lower qLower.le qLe
    have pCap := (longCaps (3 / 32) qLower.le).1.le
    have tCap := (longCaps (3 / 32) qLower.le).2.le
    have pEq : long.ramp (log (p : ℝ)) = revisedUpperLongWeight length p :=
      sprintTailSwitched_oldLongHat_eq lower p (by linarith only [pCap])
    have tEq : long.ramp (log (t : ℝ)) = revisedUpperLongWeight length t :=
      sprintTailSwitched_oldLongHat_eq lower t (by linarith only [tCap])
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    let den := sprintTailSwitchedDenominator radius q
    have capDiv : (1 : ℝ) ≤ cap * (den ^ 2 / mass ^ 2) := by
      have charge : mass ^ 2 / den ^ 2 ≤ cap := collision (q,p,t) member
      have denPos : 0 < den ^ 2 := sq_pos_of_ne_zero (denominatorNonzero (q,p,t) member)
      have massPos : 0 < mass ^ 2 := sq_pos_of_ne_zero massNonzero
      rw [← mul_div_assoc]
      exact (one_le_div massPos).2 ((div_le_iff₀ denPos).mp charge)
    have attenuation : 1 - revisedUpperLongWeight length q / 3 ≤ 1 := by
      linarith only [revisedUpperLongWeight_nonneg length q]
    have shortBound : 1 - revisedUpperLongWeight length q / 3 ≤ cap * (den ^ 2 / mass ^ 2) :=
      attenuation.trans capDiv
    let base := pilotPoissonPacketProfileWeight N (q,p,t) * revisedUpperLongWeight length p *
      revisedUpperLongWeight length t * switchedHeadIndicator N (N - q * p * t) / 4 *
      switchedPhysicalSquare N radius q p t
    have baseNonneg : 0 ≤ base := by
      unfold base
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (sprintTailSwitched_profile_nonneg lower _) (revisedUpperLongWeight_nonneg _ _))
        (revisedUpperLongWeight_nonneg _ _)) (sprintTailSwitched_head_nonneg _ _)) (by norm_num))
        (switchedPhysicalSquare_nonnegative _ _ _ _ _)
    calc
      _ = (1 - revisedUpperLongWeight length q / 3) * base := by dsimp [actual, base]; ring
      _ ≤ (cap * (den ^ 2 / mass ^ 2)) * base := mul_le_mul_of_nonneg_right shortBound baseNonneg
      _ = _ := by
        change _ = cap * (pilotPoissonPacketProfileWeight N (q,p,t) *
          (short.ramp (log (q : ℝ)) * long.ramp (log (p : ℝ)) * long.ramp (log (t : ℝ)) *
            switchedHeadIndicator N (N - q * p * t)) / 4 * sprintTailSwitchedUniformSquare N radius q p t)
        rw [shortOne, pEq, tEq]
        unfold base sprintTailSwitchedUniformSquare den mass
        ring
  have virtual : 0 ≤ switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList := by
    apply (switchedVirtualSurvivalProduct_pos _ ?_).le
    intro p member
    exact (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (mem_filter.mp (mem_toList.mp member)).1).1
  refine (switchedCoreScore_le_MellinWeighted positive).trans ?_
  change _ * (∑ triple ∈ switchedAmbientTriples N, actual triple) ≤ _
  unfold sprintTailSwitchedSmoothCore
  rw [mul_left_comm cap]
  apply mul_le_mul_of_nonneg_left _ virtual
  rw [mul_sum]
  exact (sum_le_sum domination).trans (sum_le_sum_of_subset_of_nonneg included
    (fun triple _ _ => mul_nonneg capNonneg (sprintTailSwitched_smoothTerm_nonneg lower radius triple)))

#print axioms sprintTailSwitched_core_le_smooth

end

end UnifiedSievePilot
