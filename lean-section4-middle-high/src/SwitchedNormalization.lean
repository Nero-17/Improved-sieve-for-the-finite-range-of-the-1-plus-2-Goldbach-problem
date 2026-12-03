import SwitchedPhysical
import OrdinaryNormalization
import SamplePairedAssembly

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def switchedAllActiveTailVolume (N : ℕ) : ℝ :=
  ∏ p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32 : ℝ) * log (N : ℝ))⌋₊, switchedVirtualSurvival p

def switchedOmittedSurvival (N : ℕ) (radius : ℝ) : ℝ :=
  ∏ p ∈ omittedSwitchedPrimes N radius, switchedVirtualSurvival p

private theorem ordinaryTailPrime_large {p : ℕ} (prime : p.Prime) (above : 7 < p) : 11 ≤ p := by
  by_contra! below
  interval_cases p <;> norm_num [Nat.prime_def_lt] at prime

/-- Exactly the omitted primes above the ordinary cutoff remain in the
switched denominator. The missing lower tail completes the all-active volume. -/
theorem switchedNormalization_split {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) :
    let radius := switchedRadius (log (N : ℝ))
    sieveScale N * switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList =
      ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
        switchedOmittedSurvival N radius := by
  intro radius
  let cutoff := exp ((3 / 32 : ℝ) * log (N : ℝ))
  let belowCutoff := ordinaryPrimePrefix ⌊cutoff⌋₊
  let missing := switchedMissingPrimes N ⌊radius⌋₊
  let omitted := omittedSwitchedPrimes N radius
  have geometric := switched_pilot_geometry left right
  have cutoffLower : 77 < cutoff := by convert geometric.2.2.1 using 2 <;> ring
  have cutoffUpper : cutoff < 80 := by convert geometric.2.2.2 using 2 <;> ring
  have cutoffNonnegative : 0 ≤ cutoff := (exp_pos _).le
  have radiusNonnegative : 0 ≤ radius := (switchedRadius_pos _).le
  have cutoffLeRadius : cutoff ≤ radius := by
    have radiusLower : 689 < radius := geometric.1
    linarith
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have headBelow : 7 ≤ cutoff := by linarith
  have lowerPart : missing.filter (fun p => p ≤ ⌊cutoff⌋₊) =
      belowCutoff.filter (fun p => p ∣ N) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨inMissing, below⟩
      obtain ⟨inUniverse, divides⟩ := mem_filter.mp inMissing
      obtain ⟨large, _, prime⟩ := switchedEligiblePrimes_spec inUniverse
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le below), by omega, prime⟩, divides⟩
    · rintro ⟨inPrefix, divides⟩
      obtain ⟨inRange, large, prime⟩ := mem_filter.mp inPrefix
      have below : p ≤ ⌊cutoff⌋₊ := Nat.le_of_lt_succ (mem_range.mp inRange)
      have radiusBound : p ≤ ⌊radius⌋₊ := below.trans (Nat.floor_mono cutoffLeRadius)
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ordinaryTailPrime_large prime large,
        radiusBound⟩, prime⟩, divides⟩, below⟩
  have upperPart : missing.filter (fun p => ¬p ≤ ⌊cutoff⌋₊) = omitted := by
    ext p
    change p ∈ missing.filter (fun p => ¬p ≤ ⌊cutoff⌋₊) ↔
      p ∈ N.primeFactors.filter (fun p : ℕ => cutoff < (p : ℝ) ∧ (p : ℝ) ≤ radius)
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨inMissing, above⟩
      obtain ⟨inUniverse, divides⟩ := mem_filter.mp inMissing
      obtain ⟨_, radiusBound, prime⟩ := switchedEligiblePrimes_spec inUniverse
      have largerCutoff := (Nat.floor_lt cutoffNonnegative).mp (lt_of_not_ge above)
      exact ⟨Nat.mem_primeFactors.mpr ⟨prime, divides, numberPositive.ne'⟩, largerCutoff,
        (Nat.le_floor_iff radiusNonnegative).mp radiusBound⟩
    · rintro ⟨isFactor, above, beforeRadius⟩
      obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp isFactor
      have above77 : 77 < p := by exact_mod_cast cutoffLower.trans above
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
        (Nat.le_floor_iff radiusNonnegative).mpr beforeRadius⟩, prime⟩, divides⟩,
        not_le_of_gt ((Nat.floor_lt cutoffNonnegative).mpr above)⟩
  have volume :
      (∏ p ∈ belowCutoff, (1 - ordinaryLocalDensity N p)) =
        ∏ p ∈ belowCutoff.filter (fun p => ¬p ∣ N), switchedVirtualSurvival p :=
    density_product_eq_filter N belowCutoff
      (fun p member => (show 2 < 7 by decide).trans (mem_filter.mp member).2.1)
  have virtualProduct :
      switchedVirtualSurvivalProduct missing.toList =
        (∏ p ∈ belowCutoff.filter (fun p => p ∣ N), switchedVirtualSurvival p) *
          ∏ p ∈ omitted, switchedVirtualSurvival p := by
    unfold switchedVirtualSurvivalProduct
    have fromList : (missing.toList.map switchedVirtualSurvival).prod =
        ∏ p ∈ missing, switchedVirtualSurvival p := by simp
    rw [fromList, ← prod_filter_mul_prod_filter_not missing (fun p => p ≤ ⌊cutoff⌋₊),
      lowerPart, upperPart]
  have wholeVolume :
      (∏ p ∈ belowCutoff.filter (fun p => p ∣ N), switchedVirtualSurvival p) *
        (∏ p ∈ belowCutoff.filter (fun p => ¬p ∣ N), switchedVirtualSurvival p) =
          switchedAllActiveTailVolume N :=
    prod_filter_mul_prod_filter_not belowCutoff (fun p => p ∣ N) _
  rw [ordinaryScale_head_mul_tail headBelow]
  change ((N : ℝ) / 6) * ordinaryHeadVolume N * (∏ p ∈ belowCutoff, (1 - ordinaryLocalDensity N p)) *
      switchedVirtualSurvivalProduct missing.toList =
        ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
          ∏ p ∈ omitted, switchedVirtualSurvival p
  rw [volume, virtualProduct, ← wholeVolume]
  ring

#print axioms switchedNormalization_split

end

end UnifiedSievePilot
